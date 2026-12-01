import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1

-- Four-point-line helpers adapted from @mattdorman, Apache-2.0.
-- https://github.com/lefttosolve2/open-math-agents/blob/35488df58dfdae7e3f3fa231439d436160e2018a/reductions/Erdos101.erdos_101.R2.H1.R4.lean
-- The original declarations are linesWithPointsFor_finite and linesWithPointsFor_erase_add_deg.

open EuclideanGeometry
open scoped Classical

private lemma catalogueFourLinesFinite (V : Finset ℝ²) :
    (linesWithPointsFor 4 (V : Set ℝ²)).Finite := by
  refine ((V ×ˢ V).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).finite_toSet.subset ?_
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma catalogueFourLinesEraseBound (W : Finset ℝ²) {p : ℝ²} :
    (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²)).ncard +
      {L ∈ linesWithPointsFor 4 (W : Set ℝ²) | p ∈ L}.ncard := by
  have hsub : linesWithPointsFor 4 (W : Set ℝ²) ⊆
      linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²) ∪
      {L ∈ linesWithPointsFor 4 (W : Set ℝ²) | p ∈ L} := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact Or.inr ⟨hL, hpL⟩
    · left
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
      have hap : a ≠ p := fun h => hpL (h ▸ left_mem_affineSpan_pair ℝ a b)
      have hbp : b ≠ p := fun h => hpL (h ▸ right_mem_affineSpan_pair ℝ a b)
      refine ⟨⟨a, Finset.mem_erase.mpr ⟨hap, ha⟩, b, Finset.mem_erase.mpr ⟨hbp, hb⟩, hab, rfl⟩, ?_⟩
      have heq : (line[ℝ, a, b] : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, a, b] : Set ℝ²) ∩ (W : Set ℝ²) := by
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
        constructor
        · rintro ⟨hxL, _, hxW⟩; exact ⟨hxL, hxW⟩
        · rintro ⟨hxL, hxW⟩; exact ⟨hxL, fun hxp => hpL (hxp ▸ hxL), hxW⟩
      rw [heq]
      exact hcard
  have hfin1 := catalogueFourLinesFinite (W.erase p)
  have hfin2 : {L ∈ linesWithPointsFor 4 (W : Set ℝ²) | p ∈ L}.Finite :=
    (catalogueFourLinesFinite W).subset (fun _ h => h.1)
  exact (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro U d hU
  let good := U.powerset.filter fun V => d * V.card < (linesWithPointsFor 4 (V : Set ℝ²)).ncard
  have hu : U ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, hU⟩
  obtain ⟨V, hv, minimal⟩ := good.exists_min_image (fun V => V.card) ⟨U, hu⟩
  obtain ⟨hpow, hrich⟩ := Finset.mem_filter.mp hv
  have hVU := Finset.mem_powerset.mp hpow
  have hnonempty : V.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    subst V
    simpa [linesWithPointsFor] using hrich
  refine ⟨V, hVU, hnonempty, ?_⟩
  intro p hp
  by_contra! hsmall
  have hbound := catalogueFourLinesEraseBound V (p := p)
  have hcard := congrArg (fun n => d * n) (Finset.card_erase_add_one hp)
  change d * ((V.erase p).card + 1) = d * V.card at hcard
  rw [Nat.mul_add, Nat.mul_one] at hcard
  have herich : d * (V.erase p).card < (linesWithPointsFor 4 (V.erase p : Set ℝ²)).ncard := by
    omega
  have hegood : V.erase p ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun _ hx => hVU (Finset.mem_of_mem_erase hx)), herich⟩
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hp)) (minimal _ hegood)
