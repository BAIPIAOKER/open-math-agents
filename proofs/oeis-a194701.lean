import OMAStatements.S_oeis_a194701

/-!
The full-edge batches agree: the exposed even vertices of the third-kind
pattern are precisely the freshly exposed vertices of the second-kind
pattern. Short diagonals are supported by an old opposite diagonal and are
added only to the diagonal batches. The common even-stage values are
unbounded, since the maximal northeast frontier evolves by Pascal parity.

The northeast frontier and coupling outline were described by chenran818
in notes 980540 and 982066 at https://lefttosolve.com/p/oeis-a194701.
-/

namespace OMA.S_oeis_a194701

theorem mem_neighbors_iff {old : Finset Segment} {p q : Point} :
    q ∈ neighbors old p ↔ ∃ e ∈ old, (e.1 = p ∧ e.2 = q) ∨ (e.2 = p ∧ e.1 = q) := by
  classical
  unfold neighbors
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, h₁ | h₂⟩, hq⟩
    · exact ⟨e, he, Or.inl ⟨h₁, by simpa [h₁] using hq⟩⟩
    · by_cases h₁ : e.1 = p
      · exact ⟨e, he, Or.inl ⟨h₁, by simpa [h₁] using hq⟩⟩
      · exact ⟨e, he, Or.inr ⟨h₂, by simpa [h₁] using hq⟩⟩
  · rintro ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩⟩
    · exact ⟨e, ⟨he, Or.inl h₁⟩, by simpa [h₁] using h₂⟩
    · refine ⟨e, ⟨he, Or.inr h₂⟩, ?_⟩
      by_cases hh : e.1 = p
      · rw [if_pos hh, h₂, ← hh, h₁]
      · rw [if_neg hh, h₁]

theorem neighbors_mono {a b : Finset Segment} (hab : a ⊆ b) (p : Point) :
    neighbors a p ⊆ neighbors b p := by
  intro q hq
  obtain ⟨e, he, hp⟩ := mem_neighbors_iff.mp hq
  exact mem_neighbors_iff.mpr ⟨e, hab he, hp⟩

theorem mem_endpoints_iff {old : Finset Segment} {p : Point} :
    p ∈ old.biUnion (fun e => {e.1, e.2}) ↔ (neighbors old p).Nonempty := by
  classical
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, he, hp | hp⟩
    · exact ⟨e.2, mem_neighbors_iff.mpr ⟨e, he, Or.inl ⟨hp.symm, rfl⟩⟩⟩
    · exact ⟨e.1, mem_neighbors_iff.mpr ⟨e, he, Or.inr ⟨hp.symm, rfl⟩⟩⟩
  · rintro ⟨q, hq⟩
    obtain ⟨e, he, ⟨hp, _⟩ | ⟨hp, _⟩⟩ := mem_neighbors_iff.mp hq
    · exact ⟨e, he, Or.inl hp.symm⟩
    · exact ⟨e, he, Or.inr hp.symm⟩

theorem mem_proposals_iff {old : Finset Segment} {p d : Point} :
    (p, d) ∈ proposals old ↔
      ∃ q, neighbors old p = {q} ∧
        d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2)) := by
  classical
  unfold proposals
  rw [Finset.mem_biUnion]
  change (∃ x, x ∈ old.biUnion (fun e => {e.1, e.2}) ∧ _) ↔ _
  constructor
  · rintro ⟨x, _, hx⟩
    change (p,d) ∈ (if (neighbors old x).card = 1 then
      (neighbors old x).biUnion (fun q =>
        (branchDirections (Int.sign (x.1 - q.1)) (Int.sign (x.2 - q.2))).image (x, ·))
      else ∅) at hx
    by_cases hc : (neighbors old x).card = 1
    · rw [if_pos hc] at hx
      obtain ⟨q, hq, hd⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp hd
      cases heq
      rcases Finset.card_eq_one.mp hc with ⟨q', hq'⟩
      have hEq : q = q' := Finset.mem_singleton.mp (hq' ▸ hq)
      exact ⟨q', hq', hEq ▸ hd'⟩
    · simp [hc] at hx
  · rintro ⟨q, hq, hd⟩
    refine ⟨p, mem_endpoints_iff.mpr ⟨q, by simp [hq]⟩, ?_⟩
    simp [hq, hd]

def freeMoves (old : Finset Segment) : Finset Segment :=
  (proposals old |>.image fullSegment).filter (fun e => ∀ f ∈ old, clashes e f = false)

theorem mem_freeMoves_iff {old : Finset Segment} {e : Segment} :
    e ∈ freeMoves old ↔
      (∃ p d, (p,d) ∈ proposals old ∧ fullSegment (p,d) = e) ∧
      ∀ f ∈ old, clashes e f = false := by
  simp [freeMoves, Prod.exists]

theorem stale_free_move_impossible {previous old : Finset Segment} {p d : Point}
    (hprev : previous ⊆ old) (haccepted : freeMoves previous ⊆ old)
    (hexisted : (neighbors previous p).Nonempty)
    (hm : (p,d) ∈ proposals old)
    (hfree : ∀ f ∈ old, clashes (fullSegment (p,d)) f = false) : False := by
  obtain ⟨q, hq, hd⟩ := mem_proposals_iff.mp hm
  have hsub : neighbors previous p ⊆ {q} := hq ▸ neighbors_mono hprev p
  obtain ⟨r, hr⟩ := hexisted
  have hrq : r = q := Finset.mem_singleton.mp (hsub hr)
  have hEq : neighbors previous p = {q} := Finset.Subset.antisymm hsub
    (Finset.singleton_subset_iff.mpr (hrq ▸ hr))
  have he : fullSegment (p,d) ∈ freeMoves previous :=
    mem_freeMoves_iff.mpr ⟨⟨p, d, mem_proposals_iff.mpr ⟨q,hEq,hd⟩, rfl⟩,
      fun f hf => hfree f (hprev hf)⟩
  have impossible := hfree _ (haccepted he)
  simp [clashes] at impossible

theorem neighbors_union (a b : Finset Segment) (p : Point) :
    neighbors (a ∪ b) p = neighbors a p ∪ neighbors b p := by
  ext q
  simp only [Finset.mem_union, mem_neighbors_iff]
  constructor
  · rintro ⟨e, he | he, hp⟩
    · exact Or.inl ⟨e, he, hp⟩
    · exact Or.inr ⟨e, he, hp⟩
  · rintro (⟨e, he, hp⟩ | ⟨e, he, hp⟩)
    · exact ⟨e, Or.inl he, hp⟩
    · exact ⟨e, Or.inr he, hp⟩

/-- If the earlier graph already touched p, matching singleton degree in the larger graph forces
the full neighbor set to have stayed fixed. -/
theorem neighbors_eq_of_subset_singleton {a b : Finset Segment} {p q : Point}
    (hab : a ⊆ b) (hb : neighbors b p = {q}) (ha : (neighbors a p).Nonempty) :
    neighbors a p = {q} := by
  have hsub : neighbors a p ⊆ {q} := hb ▸ neighbors_mono hab p
  obtain ⟨r, hr⟩ := ha
  have hrq : r = q := Finset.mem_singleton.mp (hsub hr)
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hrq ▸ hr))

theorem segment_incident (p q : Point) :
    ((segment p q).1 = p ∧ (segment p q).2 = q) ∨
      ((segment p q).2 = p ∧ (segment p q).1 = q) := by
  unfold segment
  split <;> simp

theorem mem_neighbors_segment {old : Finset Segment} {p q : Point}
    (h : segment p q ∈ old) : q ∈ neighbors old p :=
  mem_neighbors_iff.mpr ⟨_, h, segment_incident p q⟩

theorem no_exposure_after_insert {old next : Finset Segment} {p q r : Point}
    (hmono : old ⊆ next) (hbefore : neighbors old p = {q})
    (hnew : segment p r ∈ next) (hdir : r ≠ q) :
    ∀ s, neighbors next p ≠ {s} := by
  intro s hs
  have hq : q ∈ neighbors next p := neighbors_mono hmono p (by simp [hbefore])
  have hr := mem_neighbors_segment hnew
  rw [hs, Finset.mem_singleton] at hq hr
  exact hdir (hr.trans hq.symm)

/-- All free proposals of the full-only automaton survive the extra state when its exposed
grid vertices are exactly the fresh ones. Off-grid starts are permanently blocked. -/
theorem freeMoves_union_eq {previous old extra : Finset Segment} {grid : Point → Prop}
    (hprev : previous ⊆ old) (haccepted : freeMoves previous ⊆ old)
    (hgrid : ∀ p d, (p,d) ∈ proposals old → grid p)
    (hexpose : ∀ p q, grid p →
      (neighbors (old ∪ extra) p = {q} ↔
        neighbors old p = {q} ∧ neighbors previous p = ∅))
    (hblocked : ∀ p d, ¬grid p → (p,d) ∈ proposals (old ∪ extra) →
      ∃ f ∈ old, clashes (fullSegment (p,d)) f = true)
    (hfit : ∀ e ∈ freeMoves old, ∀ f ∈ extra, clashes e f = false) :
    freeMoves (old ∪ extra) = freeMoves old := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨p, d, hp, rfl⟩, hfit'⟩ := mem_freeMoves_iff.mp he
    have hpgrid : grid p := by
      by_contra h
      obtain ⟨f, hf, hf'⟩ := hblocked p d h hp
      exact Bool.noConfusion (hf'.symm.trans (hfit' f (Finset.mem_union_left extra hf)))
    obtain ⟨q, hq, hd⟩ := mem_proposals_iff.mp hp
    exact mem_freeMoves_iff.mpr ⟨⟨p, d,
      mem_proposals_iff.mpr ⟨q, ((hexpose p q hpgrid).mp hq).1, hd⟩, rfl⟩,
      fun f hf => hfit' f (Finset.mem_union_left extra hf)⟩
  · intro he
    obtain ⟨⟨p, d, hp, rfl⟩, hfit'⟩ := mem_freeMoves_iff.mp he
    obtain ⟨q, hq, hd⟩ := mem_proposals_iff.mp hp
    have hEmpty : neighbors previous p = ∅ := by
      by_contra h
      exact stale_free_move_impossible hprev haccepted (Finset.nonempty_iff_ne_empty.mpr h) hp hfit'
    refine mem_freeMoves_iff.mpr ⟨⟨p, d,
      mem_proposals_iff.mpr ⟨q, (hexpose p q (hgrid p d hp)).mpr ⟨hq,hEmpty⟩, hd⟩, rfl⟩, ?_⟩
    intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact hfit' f hf
    · exact hfit _ he f hf

/-- Retiring each exposed vertex during the update and attaching shorts only at old vertices
preserves the fresh-exposure invariant. -/
theorem fresh_exposure_step {old next extra extraNext : Finset Segment} {p q : Point}
    (hmono : old ∪ extra ⊆ next ∪ extraNext)
    (hextra : neighbors old p = ∅ → neighbors extraNext p = ∅)
    (hretire : ∀ r, neighbors (old ∪ extra) p = {r} →
      ∀ s, neighbors (next ∪ extraNext) p ≠ {s}) :
    neighbors (next ∪ extraNext) p = {q} ↔
      neighbors next p = {q} ∧ neighbors old p = ∅ := by
  constructor
  · intro h
    have hEmpty : neighbors old p = ∅ := by
      by_contra hne
      have hnonempty : (neighbors (old ∪ extra) p).Nonempty := by
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact ⟨r, neighbors_mono (fun _ hx => Finset.mem_union_left extra hx) p hr⟩
      exact hretire q (neighbors_eq_of_subset_singleton hmono h hnonempty) q h
    rw [neighbors_union, hextra hEmpty, Finset.union_empty] at h
    exact ⟨h, hEmpty⟩
  · rintro ⟨h, hEmpty⟩
    rw [neighbors_union, hextra hEmpty, Finset.union_empty, h]

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def GridEven (p : Point) : Prop := Even p.1 ∧ Even p.2

def GridLong (e : Segment) : Prop :=
  GridEven e.1 ∧
    (e.2 = extend e.1 (0, 1) 2 ∨ e.2 = extend e.1 (1, 0) 2 ∨
      e.2 = extend e.1 (1, 1) 2 ∨ e.2 = extend e.1 (1, -1) 2)

theorem gridEven_coordinates {p : Point} :
    GridEven p ↔ ∃ x y : ℤ, p = (2 * x, 2 * y) := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨x, y, Prod.ext (by change p.1 = 2 * x; omega)
      (by change p.2 = 2 * y; omega)⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨⟨x, by change 2 * x = x + x; omega⟩,
      ⟨y, by change 2 * y = y + y; omega⟩⟩

theorem gridEven_extend_two {p d : Point} (hp : GridEven p) : GridEven (extend p d 2) := by
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp hp
  refine gridEven_coordinates.mpr ⟨x + d.1, y + d.2, ?_⟩
  apply Prod.ext <;> simp [extend] <;> ring

theorem gridLong_end_even {e : Segment} (he : GridLong e) : GridEven e.2 := by
  rcases he with ⟨ha, hb⟩
  rcases hb with h | h | h | h <;> rw [h] <;> exact gridEven_extend_two ha

theorem gridLong_fullSegment {p d : Point} (hp : GridEven p)
    (hx : -1 ≤ d.1 ∧ d.1 ≤ 1) (hy : -1 ≤ d.2 ∧ d.2 ≤ 1) (hne : d ≠ (0, 0)) :
    GridLong (fullSegment (p, d)) := by
  have htip : GridEven (extend p d 2) := gridEven_extend_two hp
  rcases d with ⟨i, j⟩
  rcases p with ⟨x, y⟩
  have hi : i = -1 ∨ i = 0 ∨ i = 1 := by
    change -1 ≤ i ∧ i ≤ 1 at hx
    omega
  have hj : j = -1 ∨ j = 0 ∨ j = 1 := by
    change -1 ≤ j ∧ j ≤ 1 at hy
    omega
  unfold fullSegment segment
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals
    first
    | exact False.elim (hne rfl)
    | rw [if_pos]
      · refine ⟨hp, ?_⟩
        simp [extend]
      · simp [extend]
    | rw [if_neg]
      · refine ⟨htip, ?_⟩
        simp [extend]
      · simp [extend]

theorem gridLong_inInterior_eq_false {p : Point} {e : Segment}
    (hp : GridEven p) (he : GridLong e) : inInterior p e = false := by
  by_contra hn
  have hin : inInterior p e = true := Bool.eq_true_of_not_eq_false hn
  rcases e with ⟨a, b⟩
  rcases he with ⟨ha, hb⟩
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp ha
  obtain ⟨u, v, rfl⟩ := gridEven_coordinates.mp hp
  obtain ⟨hleft, hright, hturn, hx₁, hx₂, hy₁, hy₂⟩ := of_decide_eq_true hin
  dsimp at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    simp [turn, extend] at hleft hright hturn hx₁ hx₂ hy₁ hy₂ <;>
    ring_nf at hturn <;> omega

def risingDiagonal (x y : ℤ) : Segment := ((2 * x, 2 * y), (2 * x + 2, 2 * y + 2))

def fallingDiagonal (x y : ℤ) : Segment := ((2 * x, 2 * y + 2), (2 * x + 2, 2 * y))

theorem gridLong_crosses_config {e f : Segment} (he : GridLong e) (hf : GridLong f)
    (hc : crosses e f = true) :
    ∃ x y : ℤ, (e = risingDiagonal x y ∧ f = fallingDiagonal x y) ∨
      (e = fallingDiagonal x y ∧ f = risingDiagonal x y) := by
  rcases e with ⟨a, b⟩
  rcases f with ⟨c, d⟩
  rcases he with ⟨ha, hb⟩
  rcases hf with ⟨hc', hd⟩
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp ha
  obtain ⟨u, v, rfl⟩ := gridEven_coordinates.mp hc'
  obtain ⟨hs, ht⟩ := of_decide_eq_true hc
  dsimp at hb hd
  rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;>
    simp [turn, extend, mul_neg_iff] at hs ht <;>
    (try ring_nf at hs) <;> (try ring_nf at ht) <;>
    try omega
  · have hu : u = x := by omega
    have hv : v = y + 1 := by omega
    subst u
    subst v
    refine ⟨x, y, Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [risingDiagonal, fallingDiagonal, extend, mul_add]
  · have hu : u = x := by omega
    have hv : v = y - 1 := by omega
    subst u
    subst v
    refine ⟨x, y - 1, Or.inr ⟨?_, ?_⟩⟩ <;>
      simp [risingDiagonal, fallingDiagonal, extend, mul_sub] <;> omega

theorem crosses_diagonals (x y : ℤ) :
    crosses (risingDiagonal x y) (fallingDiagonal x y) = true ∧
      crosses (fallingDiagonal x y) (risingDiagonal x y) = true := by
  constructor <;> apply decide_eq_true <;> constructor <;>
    norm_num [risingDiagonal, fallingDiagonal, turn]

theorem gridLong_crosses_iff {e f : Segment} (he : GridLong e) (hf : GridLong f) :
    crosses e f = true ↔
      ∃ x y : ℤ, (e = risingDiagonal x y ∧ f = fallingDiagonal x y) ∨
        (e = fallingDiagonal x y ∧ f = risingDiagonal x y) := by
  constructor
  · exact gridLong_crosses_config he hf
  · rintro ⟨x, y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (crosses_diagonals x y).1
    · exact (crosses_diagonals x y).2

theorem gridLong_crosses_opposite {e f : Segment} (he : GridLong e) (hf : GridLong f)
    (hc : crosses e f = true) : f = ((e.1.1, e.2.2), (e.2.1, e.1.2)) := by
  obtain ⟨x, y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := gridLong_crosses_config he hf hc <;> rfl

def gridColor (p : Point) : ℤ := (p.1 / 2 + p.2 / 2) % 2

theorem gridLong_crosses_endpoint_color {e f : Segment} {p q : Point}
    (he : GridLong e) (hf : GridLong f) (hc : crosses e f = true)
    (hp : p = e.1 ∨ p = e.2) (hq : q = f.1 ∨ q = f.2) :
    gridColor p ≠ gridColor q := by
  obtain ⟨x, y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := gridLong_crosses_config he hf hc <;>
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    simp only [gridColor, risingDiagonal, fallingDiagonal] <;> omega

theorem gridLong_crosses_color {e f : Segment} (he : GridLong e) (hf : GridLong f)
    (hc : crosses e f = true) : gridColor e.1 ≠ gridColor f.1 :=
  gridLong_crosses_endpoint_color he hf hc (Or.inl rfl) (Or.inl rfl)

theorem gridLong_crosses_midpoint {e f : Segment} (he : GridLong e) (hf : GridLong f)
    (hc : crosses e f = true) :
    (e.1.1 + e.2.1, e.1.2 + e.2.2) = (f.1.1 + f.2.1, f.1.2 + f.2.2) := by
  obtain ⟨x, y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := gridLong_crosses_config he hf hc <;>
    simp [risingDiagonal, fallingDiagonal, add_comm]

theorem gridLong_clashes {e f : Segment} (he : GridLong e) (hf : GridLong f) :
    clashes e f = ((e == f) || crosses e f) := by
  simp [clashes, gridLong_inInterior_eq_false he.1 hf,
    gridLong_inInterior_eq_false (gridLong_end_even he) hf,
    gridLong_inInterior_eq_false hf.1 he,
    gridLong_inInterior_eq_false (gridLong_end_even hf) he]

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def axis (e : Segment) : Prop := e.1.1 = e.2.1 ∨ e.1.2 = e.2.2

def axisStep (d : Point) : Prop := d.1 = 0 ∨ d.2 = 0

theorem segment_axis (p q : Point) : axis (segment p q) ↔ p.1 = q.1 ∨ p.2 = q.2 := by
  unfold segment axis
  split <;> simp [eq_comm]

theorem fullSegment_axis (p d : Point) : axis (fullSegment (p,d)) ↔ axisStep d := by
  rw [fullSegment, segment_axis]
  simp only [extend, axisStep, Prod.fst, Prod.snd]
  constructor
  · rintro (hx | hy)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (hx | hy)
    · simp [hx]
    · simp [hy]

def validUnitStep (d : Point) : Prop :=
  (-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2 ∧ d.2 ≤ 1) ∧ d ≠ (0,0)

theorem parent_axes_and_direction {e : Segment} {p q d : Point} (he : GridLong e)
    (hpq : (e.1 = p ∧ e.2 = q) ∨ (e.2 = p ∧ e.1 = q))
    (hd : d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2))) :
    validUnitStep d ∧ (axisStep d ↔ ¬axis e) ∧
      extend p d 2 ≠ q ∧ extend p d 1 ≠ q := by
  rcases e with ⟨a, b⟩
  rcases a with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  rcases he.2 with hh | hh | hh | hh <;>
    simp only [Prod.fst, Prod.snd] at hh <;> subst b <;>
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [extend, Prod.fst, Prod.snd] at hd ⊢ <;>
    ring_nf at hd <;>
    norm_num [branchDirections,
      show Int.sign (-2 : ℤ) = -1 by decide,
      show Int.sign (2 : ℤ) = 1 by decide,
      show Int.sign (0 : ℤ) = 0 by decide,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd <;>
    rcases hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> subst u <;> subst v <;>
    simp [validUnitStep, axis, axisStep, extend, Prod.mk.injEq] <;> omega

theorem gridColor_extend_two {p d : Point} (hp : GridEven p) (h : validUnitStep d) :
    (axisStep d → gridColor (extend p d 2) = (gridColor p + 1) % 2) ∧
    (¬axisStep d → gridColor (extend p d 2) = gridColor p) := by
  obtain ⟨x,y,rfl⟩ := gridEven_coordinates.mp hp
  rcases d with ⟨u,v⟩
  rcases h with ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩,hne⟩
  change -1 ≤ u at hu₁
  change u ≤ 1 at hu₂
  change -1 ≤ v at hv₁
  change v ≤ 1 at hv₂
  interval_cases u <;> interval_cases v <;>
    simp [extend, gridColor, axisStep] at * <;> omega

theorem gridLong_color_endpoints {e : Segment} (he : GridLong e) (hn : ¬axis e) :
    gridColor e.1 = gridColor e.2 := by
  unfold axis at hn
  rcases he with ⟨he, hu | hu | hu | hu⟩ <;> rw [hu] at hn ⊢
  · exfalso
    exact hn (Or.inl (by simp [extend]))
  · exfalso
    exact hn (Or.inr (by simp [extend]))
  · exact ((gridColor_extend_two he (by unfold validUnitStep; decide : validUnitStep (1,1))).2
      (by unfold axisStep; decide)).symm
  · exact ((gridColor_extend_two he (by unfold validUnitStep; decide : validUnitStep (1,-1))).2
      (by unfold axisStep; decide)).symm

theorem fullSegment_start_incident (p d : Point) :
    (fullSegment (p,d)).1 = p ∨ (fullSegment (p,d)).2 = p := by
  rcases segment_incident p (extend p d 2) with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem mem_freeMoves_start {old : Finset Segment}
    (hgrid : ∀ e ∈ old, GridLong e) {e : Segment} (he : e ∈ freeMoves old) :
    ∃ p q d parent, neighbors old p = {q} ∧ parent ∈ old ∧
      ((parent.1 = p ∧ parent.2 = q) ∨ (parent.2 = p ∧ parent.1 = q)) ∧
      e = fullSegment (p,d) ∧ GridEven p ∧ validUnitStep d ∧
      (axis e ↔ ¬axis parent) ∧ extend p d 2 ≠ q ∧ extend p d 1 ≠ q := by
  obtain ⟨⟨p,d,hm,rfl⟩,_⟩ := mem_freeMoves_iff.mp he
  obtain ⟨q,hq,hd⟩ := mem_proposals_iff.mp hm
  obtain ⟨parent,hpar,hpq⟩ := mem_neighbors_iff.mp (show q ∈ neighbors old p by simp [hq])
  have hL : GridLong parent := hgrid _ hpar
  have hp : GridEven p := by
    rcases hpq with ⟨hp,_⟩ | ⟨hp,_⟩
    · exact hp ▸ hL.1
    · exact hp ▸ gridLong_end_even hL
  obtain ⟨hv,haxis,h2,h1⟩ := parent_axes_and_direction hL hpq hd
  exact ⟨p,q,d,parent,hq,hpar,hpq,rfl,hp,hv,(fullSegment_axis p d).trans haxis,h2,h1⟩

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def Incident (e : Segment) (p q : Point) : Prop :=
  (e.1 = p ∧ e.2 = q) ∨ (e.2 = p ∧ e.1 = q)

theorem freeMoves_gridLong {old : Finset Segment} (hgrid : ∀ e ∈ old, GridLong e)
    {e : Segment} (he : e ∈ freeMoves old) : GridLong e := by
  obtain ⟨p,q,d,parent,_,_,_,rfl,hp,hv,_,_,_⟩ := mem_freeMoves_start hgrid he
  exact gridLong_fullSegment hp hv.1 hv.2.1 hv.2.2

structure FullPhase (previous old : Finset Segment) (axial : Bool) (color : ℤ) : Prop where
  mono : previous ⊆ old
  accepted : freeMoves previous ⊆ old
  grid : ∀ e ∈ old, GridLong e
  fresh : ∀ p q, neighbors old p = {q} → neighbors previous p = ∅ →
    ∀ e ∈ old, Incident e p q → (axis e ↔ axial = true) ∧ gridColor p = color

theorem freeMoves_phase_spec {previous old : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) {e : Segment} (he : e ∈ freeMoves old) :
    ∃ p d, e = fullSegment (p,d) ∧ (neighbors old p).Nonempty ∧
      GridEven p ∧ validUnitStep d ∧
      (axis e ↔ axial = false) ∧ gridColor p = color := by
  obtain ⟨p,d,hm,her⟩ := (mem_freeMoves_iff.mp he).1
  have hfit := (mem_freeMoves_iff.mp he).2
  obtain ⟨q,hq,hd⟩ := mem_proposals_iff.mp hm
  have hEmpty : neighbors previous p = ∅ := by
    by_contra hne
    exact stale_free_move_impossible h.mono h.accepted
      (Finset.nonempty_iff_ne_empty.mpr hne) hm (her.symm ▸ hfit)
  obtain ⟨parent,hpar,hpq⟩ := mem_neighbors_iff.mp (show q ∈ neighbors old p by simp [hq])
  obtain ⟨hv,haxis,_,_⟩ := parent_axes_and_direction (h.grid _ hpar) hpq hd
  obtain ⟨hparaxis,hcol⟩ := h.fresh p q hq hEmpty parent hpar hpq
  have hg : GridEven p := by
    rcases hpq with ⟨hp,_⟩ | ⟨hp,_⟩
    · exact hp ▸ (h.grid _ hpar).1
    · exact hp ▸ gridLong_end_even (h.grid _ hpar)
  refine ⟨p,d,her.symm,⟨q,by simp [hq]⟩,hg,hv,?_,hcol⟩
  rw [← her, fullSegment_axis, haxis, hparaxis]
  cases axial <;> simp

theorem crossing_nonaxial {e f : Segment} (he : GridLong e) (hf : GridLong f)
    (hc : crosses e f = true) : ¬axis e ∧ ¬axis f := by
  obtain ⟨x,y,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := gridLong_crosses_config he hf hc <;>
    simp only [axis, risingDiagonal, fallingDiagonal, Prod.fst, Prod.snd] <;> omega

theorem freeMoves_withoutMutualClashes {previous old : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) :
    withoutMutualClashes (freeMoves old) = freeMoves old := by
  unfold withoutMutualClashes
  apply Finset.filter_true_of_mem
  intro e he f hf hne
  have heL := freeMoves_gridLong h.grid he
  have hfL := freeMoves_gridLong h.grid hf
  rw [gridLong_clashes heL hfL]
  have heq : (e == f) = false := by simpa using hne.symm
  simp only [heq, Bool.false_or]
  by_contra hcross
  have hc : crosses e f = true := Bool.eq_true_of_not_eq_false hcross
  obtain ⟨hneax,hnfax⟩ := crossing_nonaxial heL hfL hc
  obtain ⟨p,d,her,_,_,_,_,hep⟩ := freeMoves_phase_spec h he
  obtain ⟨q,v,hfr,_,_,_,_,hfq⟩ := freeMoves_phase_spec h hf
  have hp : gridColor e.1 = gridColor p := by
    rcases fullSegment_start_incident p d with hp | hp
    · rw [her, hp]
    · rw [← her] at hp
      rw [gridLong_color_endpoints heL hneax, hp]
  have hq : gridColor f.1 = gridColor q := by
    rcases fullSegment_start_incident q v with hq | hq
    · rw [hfr, hq]
    · rw [← hfr] at hq
      rw [gridLong_color_endpoints hfL hnfax, hq]
  exact gridLong_crosses_color heL hfL hc (hp.trans (hep.trans (hfq.symm.trans hq.symm)))

theorem incident_first_or_tip {p d v q : Point}
    (h : Incident (fullSegment (p,d)) v q) :
    v = p ∨ v = extend p d 2 := by
  rcases segment_incident p (extend p d 2) with hp | hp <;>
    rcases h with h | h
  · exact Or.inl (h.1.symm.trans hp.1)
  · exact Or.inr (h.1.symm.trans hp.2)
  · exact Or.inr (h.1.symm.trans hp.2)
  · exact Or.inl (h.1.symm.trans hp.1)

theorem fullPhase_advance {previous old : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) :
    FullPhase old (old ∪ freeMoves old) (!axial)
      (if axial then color else (color + 1) % 2) := by
  constructor
  · intro e he
    exact Finset.mem_union_left _ he
  · intro e he
    exact Finset.mem_union_right _ he
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact h.grid _ he
    · exact freeMoves_gridLong h.grid he
  · intro v q _ hEmpty e he hi
    have heFree : e ∈ freeMoves old := by
      rcases Finset.mem_union.mp he with he | he
      · have hq := mem_neighbors_iff.mpr ⟨e,he,hi⟩
        simp [hEmpty] at hq
      · exact he
    obtain ⟨p,d,her,hp,hpg,hv,hax,hcol⟩ := freeMoves_phase_spec h heFree
    have htip : v = extend p d 2 := by
      rcases incident_first_or_tip (her ▸ hi) with hpv | hvv
      · rw [hpv] at hEmpty
        simp [hEmpty] at hp
      · exact hvv
    refine ⟨by cases axial <;> simpa using hax, ?_⟩
    rw [htip]
    cases axial
    · have hda : axisStep d := (fullSegment_axis p d).mp (her ▸ hax.mpr rfl)
      simpa [hcol] using (gridColor_extend_two hpg hv).1 hda
    · have hda : ¬axisStep d := by
        intro hds
        have hAxis : axis e := her.symm ▸ (fullSegment_axis p d).mpr hds
        exact Bool.noConfusion (hax.mp hAxis)
      simpa [hcol] using (gridColor_extend_two hpg hv).2 hda

theorem second_added_eq_free {previous old : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) : added false old = freeMoves old := by
  simpa [added, freeMoves] using freeMoves_withoutMutualClashes h

def roundAxial : ℕ → Bool
  | 0 => false
  | n + 1 => !roundAxial n

def roundColor : ℕ → ℤ
  | 0 => 0
  | n + 1 => if roundAxial n then roundColor n else (roundColor n + 1) % 2

theorem roundAxial_even (n : ℕ) : roundAxial (2 * n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, roundAxial, roundAxial, ih]
    rfl

theorem roundAxial_odd (n : ℕ) : roundAxial (2 * n + 1) = true := by
  simp [roundAxial, roundAxial_even]

theorem seed_phase :
    FullPhase (pattern false 0) (pattern false 1) (roundAxial 0) (roundColor 0) := by
  have hs : segment (0,0) (2,2) = ((0,0),(2,2)) := rfl
  constructor
  · simp [pattern]
  · simp [pattern, freeMoves, proposals]
  · simp only [pattern, Finset.mem_singleton, hs]
    rintro _ rfl
    exact ⟨gridEven_coordinates.mpr ⟨0,0,rfl⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · intro p q _ _ e he hi
    simp only [pattern, Finset.mem_singleton, hs] at he
    subst e
    rcases hi with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;>
      simp only [Prod.fst, Prod.snd] at hp hq <;> subst p <;> subst q <;>
      norm_num [axis, gridColor, roundAxial, roundColor]

theorem second_fullPhase (n : ℕ) : FullPhase (pattern false n) (pattern false (n+1))
    (roundAxial n) (roundColor n) := by
  induction n with
  | zero => exact seed_phase
  | succ n ih =>
    have hs := fullPhase_advance ih
    rw [show pattern false (n+1+1) = pattern false (n+1) ∪ added false (pattern false (n+1)) by rfl,
      second_added_eq_free ih]
    exact hs

theorem disjoint_freeMoves (old : Finset Segment) : Disjoint old (freeMoves old) := by
  refine Finset.disjoint_left.mpr fun e ho hf => ?_
  have h := (mem_freeMoves_iff.mp hf).2 e ho
  simp [clashes] at h

theorem second_count_succ (n : ℕ) : count false (n+2) = (freeMoves (pattern false (n+1))).card := by
  have h := second_added_eq_free (second_fullPhase n)
  rw [count, show n+2-1 = n+1 by omega]
  change ((pattern false (n+1)) ∪ added false (pattern false (n+1))).card -
    (pattern false (n+1)).card = _
  rw [h, Finset.card_union_of_disjoint (disjoint_freeMoves _)]
  omega

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def DiagonalStep (d : Point) : Prop := (d.1 = -1 ∨ d.1 = 1) ∧ (d.2 = -1 ∨ d.2 = 1)

def halfSegment (p d : Point) : Segment := segment p (extend p d 1)

def halfBlocker (p d : Point) : Segment :=
  segment (extend p (d.1, 0) 2) (extend p (0, d.2) 2)

theorem geometry_crosses_comm (e f : Segment) : crosses e f = crosses f e := by
  simp [crosses, and_comm]

theorem geometry_turn_swap (a b c : Point) : turn b a c = -turn a b c := by
  unfold turn
  ring

theorem geometry_crosses_segment_left (a b : Point) (e : Segment) :
    crosses (segment a b) e = crosses (a, b) e := by
  unfold segment
  split
  · rfl
  · simp [crosses, geometry_turn_swap a b, mul_comm (turn e.1 e.2 b)]

theorem geometry_crosses_segment_right (a b : Point) (e : Segment) :
    crosses e (segment a b) = crosses e (a, b) := by
  rw [geometry_crosses_comm e, geometry_crosses_segment_left, geometry_crosses_comm _ e]

theorem geometry_inInterior_segment (p a b : Point) :
    inInterior p (segment a b) = inInterior p (a, b) := by
  unfold segment
  split
  · rfl
  · simp [inInterior, geometry_turn_swap a b, min_comm, max_comm, and_left_comm]

theorem geometry_segment_tip (p q : Point) : (segment p q).1 = q ∨ (segment p q).2 = q := by
  unfold segment
  split_ifs <;> simp

theorem halfTip_not_gridEven {p d : Point} (hp : GridEven p) (hd : DiagonalStep d) :
    ¬ GridEven (extend p d 1) := by
  intro htip
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp hp
  obtain ⟨u, v, ht⟩ := gridEven_coordinates.mp htip
  have hx := congrArg Prod.fst ht
  rcases hd.1 with h | h <;> simp [extend, h] at hx <;> omega

theorem gridColor_diagonal_extend_two {p d : Point} (hp : GridEven p) (hd : DiagonalStep d) :
    gridColor (extend p d 2) = gridColor p := by
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp hp
  rcases hd with ⟨h₁ | h₁, h₂ | h₂⟩ <;> simp [extend, gridColor, h₁, h₂] <;> omega

theorem halfSegment_inInterior_false {p d : Point} (hd : DiagonalStep d) (r : Point) :
    inInterior r (halfSegment p d) = false := by
  rw [halfSegment, geometry_inInterior_segment]
  by_contra hn
  have hs := Bool.eq_true_of_not_eq_false hn
  obtain ⟨hleft, hright, ht, hx₁, hx₂, _, _⟩ := of_decide_eq_true hs
  rcases p with ⟨x, y⟩
  rcases d with ⟨i, j⟩
  rcases r with ⟨u, v⟩
  rcases hd with ⟨hi, hj⟩
  dsimp at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [turn, extend] at hleft hright ht hx₁ hx₂ <;>
    ring_nf at ht <;> omega

theorem halfSegment_ne_gridLong {p d : Point} {e : Segment}
    (hp : GridEven p) (hd : DiagonalStep d) (he : GridLong e) : halfSegment p d ≠ e := by
  intro h
  have htip : (halfSegment p d).1 = extend p d 1 ∨ (halfSegment p d).2 = extend p d 1 :=
    geometry_segment_tip p (extend p d 1)
  rw [h] at htip
  apply halfTip_not_gridEven hp hd
  rcases htip with h₁ | h₂
  · exact h₁ ▸ he.1
  · exact h₂ ▸ gridLong_end_even he

theorem crosses_half_gridLong_eq_false {p d : Point} {e : Segment}
    (hp : GridEven p) (hd : DiagonalStep d) (he : GridLong e) :
    crosses (halfSegment p d) e = false := by
  rw [halfSegment, geometry_crosses_segment_left]
  by_contra hn
  obtain ⟨hs, ht⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false hn)
  rcases e with ⟨a, b⟩
  rcases he with ⟨ha, hb⟩
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp hp
  obtain ⟨u, v, rfl⟩ := gridEven_coordinates.mp ha
  rcases d with ⟨i, j⟩
  rcases hd with ⟨hi, hj⟩
  dsimp at hi hj hb
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    simp [turn, extend, mul_neg_iff] at hs ht <;>
    (try ring_nf at hs) <;> (try ring_nf at ht) <;> omega

theorem crosses_half_half_eq_false {p q d f : Point}
    (hp : GridEven p) (hq : GridEven q) (hd : DiagonalStep d) (hf : DiagonalStep f) :
    crosses (halfSegment p d) (halfSegment q f) = false := by
  unfold halfSegment
  rw [geometry_crosses_segment_left, geometry_crosses_segment_right]
  by_contra hn
  obtain ⟨hs, ht⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false hn)
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp hp
  obtain ⟨u, v, rfl⟩ := gridEven_coordinates.mp hq
  rcases d with ⟨i, j⟩
  rcases f with ⟨k, l⟩
  rcases hd with ⟨hi, hj⟩
  rcases hf with ⟨hk, hl⟩
  dsimp at hi hj hk hl
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp [turn, extend, mul_neg_iff] at hs ht <;>
    (try ring_nf at hs) <;> (try ring_nf at ht) <;> omega

theorem halfSegment_shortFits (p d : Point) (e : Segment) :
    shortFits p (extend p d 1) e =
      !(halfSegment p d == e || crosses (halfSegment p d) e || inInterior p e ||
        inInterior e.1 (halfSegment p d) || inInterior e.2 (halfSegment p d)) := rfl

theorem shortFits_gridLong {p d : Point} {e : Segment}
    (hp : GridEven p) (hd : DiagonalStep d) (he : GridLong e) :
    shortFits p (extend p d 1) e = true := by
  simp [halfSegment_shortFits, halfSegment_ne_gridLong hp hd he,
    crosses_half_gridLong_eq_false hp hd he, gridLong_inInterior_eq_false hp he,
    halfSegment_inInterior_false hd]

theorem clashes_halfSegment_eq_false {p q d f : Point}
    (hp : GridEven p) (hd : DiagonalStep d) (hq : GridEven q) (hf : DiagonalStep f)
    (hne : halfSegment p d ≠ halfSegment q f) :
    clashes (halfSegment p d) (halfSegment q f) = false := by
  simp [clashes, hne, crosses_half_half_eq_false hp hq hd hf,
    halfSegment_inInterior_false hd, halfSegment_inInterior_false hf]

theorem shortFits_halfSegment {p q d f : Point}
    (hp : GridEven p) (hd : DiagonalStep d) (hq : GridEven q) (hf : DiagonalStep f)
    (hne : halfSegment p d ≠ halfSegment q f) :
    shortFits p (extend p d 1) (halfSegment q f) = true := by
  simp [halfSegment_shortFits, hne, crosses_half_half_eq_false hp hq hd hf,
    halfSegment_inInterior_false hd, halfSegment_inInterior_false hf]

theorem half_tip_interior_gridLong_config {p d : Point} {e : Segment}
    (hp : GridEven p) (hd : DiagonalStep d) (he : GridLong e)
    (hinterior : inInterior (extend p d 1) e = true) :
    e = fullSegment (p, d) ∨ e = halfBlocker p d := by
  rcases e with ⟨a, b⟩
  rcases he with ⟨ha, hb⟩
  obtain ⟨x, y, rfl⟩ := gridEven_coordinates.mp hp
  obtain ⟨u, v, rfl⟩ := gridEven_coordinates.mp ha
  obtain ⟨_, _, ht, hx₁, hx₂, hy₁, hy₂⟩ := of_decide_eq_true hinterior
  rcases d with ⟨i, j⟩
  rcases hd with ⟨hi, hj⟩
  dsimp at hi hj hb
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    simp [turn, extend] at ht hx₁ hx₂ hy₁ hy₂ <;> (try ring_nf at ht) <;>
    try omega
  all_goals
    simp [fullSegment, halfBlocker, segment, extend] <;> omega

theorem full_crosses_halfBlocker (p d : Point) (hd : DiagonalStep d) :
    crosses (fullSegment (p, d)) (halfBlocker p d) = true := by
  rw [fullSegment, halfBlocker, geometry_crosses_segment_left, geometry_crosses_segment_right]
  rcases p with ⟨x, y⟩
  rcases d with ⟨i, j⟩
  rcases hd with ⟨hi, hj⟩
  dsimp at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    apply decide_eq_true <;> constructor <;> norm_num [turn, extend]

theorem halfBlocker_as_opposite (p d : Point) (hd : DiagonalStep d) :
    let e := fullSegment (p, d)
    halfBlocker p d = ((e.1.1, e.2.2), (e.2.1, e.1.2)) := by
  rcases p with ⟨x, y⟩
  rcases d with ⟨i, j⟩
  rcases hd with ⟨hi, hj⟩
  dsimp at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [fullSegment, halfBlocker, segment, extend]

theorem gridLong_crosses_fullSegment_blocker {p d : Point} {f : Segment}
    (hp : GridEven p) (hd : DiagonalStep d) (hf : GridLong f)
    (hc : crosses (fullSegment (p, d)) f = true) : f = halfBlocker p d := by
  have hx : -1 ≤ d.1 ∧ d.1 ≤ 1 := by rcases hd.1 with h | h <;> omega
  have hy : -1 ≤ d.2 ∧ d.2 ≤ 1 := by rcases hd.2 with h | h <;> omega
  have hne : d ≠ (0, 0) := by
    rintro rfl
    have h := hd.1
    omega
  exact (gridLong_crosses_opposite (gridLong_fullSegment hp hx hy hne) hf hc).trans
    (halfBlocker_as_opposite p d hd).symm

theorem half_tip_inInterior_blocker {p d : Point} (hd : DiagonalStep d) :
    inInterior (extend p d 1) (halfBlocker p d) = true := by
  rw [halfBlocker, geometry_inInterior_segment]
  rcases p with ⟨x, y⟩
  rcases d with ⟨i, j⟩
  rcases hd with ⟨hi, hj⟩
  dsimp at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    apply decide_eq_true <;> norm_num [turn, extend]

theorem gridLong_clashes_half_of_blocker_free {p d : Point} {e : Segment}
    (hp : GridEven p) (hd : DiagonalStep d) (he : GridLong e)
    (hfree : clashes e (halfBlocker p d) = false) : clashes e (halfSegment p d) = false := by
  have htip : inInterior (extend p d 1) e = false := by
    by_contra hn
    rcases half_tip_interior_gridLong_config hp hd he (Bool.eq_true_of_not_eq_false hn) with h | h
    · simp [h, clashes, full_crosses_halfBlocker p d hd] at hfree
    · simp [h, clashes] at hfree
  have hstart := gridLong_inInterior_eq_false hp he
  have hpoints : inInterior (halfSegment p d).1 e = false ∧
      inInterior (halfSegment p d).2 e = false := by
    unfold halfSegment segment
    split_ifs
    · exact ⟨hstart, htip⟩
    · exact ⟨htip, hstart⟩
  simp [clashes, Ne.symm (halfSegment_ne_gridLong hp hd he), geometry_crosses_comm e,
    crosses_half_gridLong_eq_false hp hd he, halfSegment_inInterior_false hd, hpoints.1, hpoints.2]

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def FreshCoupling (previous old extra : Finset Segment) : Prop :=
  ∀ p q, GridEven p → (neighbors (old ∪ extra) p = {q} ↔
    neighbors old p = {q} ∧ neighbors previous p = ∅)

def SupportedHalves (old extra : Finset Segment) : Prop :=
  ∀ f ∈ extra, ∃ p d, GridEven p ∧ DiagonalStep d ∧
    f = halfSegment p d ∧ halfBlocker p d ∈ old ∧ (neighbors old p).Nonempty

def rawHalves (old full : Finset Segment) : Finset Segment :=
  ((proposals old).filter fun (p,d) =>
      let tip := extend p d 1
      d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ fullSegment (p,d) ∉ full ∧
        ∀ f ∈ old ∪ full, shortFits p tip f = true).image fun (p,d) => halfSegment p d

theorem mem_rawHalves_iff {old full : Finset Segment} {e : Segment} :
    e ∈ rawHalves old full ↔
      ∃ p d, (p,d) ∈ proposals old ∧
      (d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ fullSegment (p,d) ∉ full ∧
        ∀ f ∈ old ∪ full, shortFits p (extend p d 1) f = true) ∧ e = halfSegment p d := by
  classical
  constructor
  · intro he
    obtain ⟨⟨p,d⟩,hp,hEq⟩ := Finset.mem_image.mp he
    exact ⟨p,d,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,hEq.symm⟩
  · rintro ⟨p,d,hp,hfit,hEq⟩
    exact Finset.mem_image.mpr ⟨(p,d),Finset.mem_filter.mpr ⟨hp,hfit⟩,hEq.symm⟩

theorem third_added_eq (old : Finset Segment) :
    added true old = let full := withoutMutualClashes (freeMoves old)
      full ∪ withoutMutualClashes (rawHalves old full) := rfl

theorem offgrid_interior {old extra : Finset Segment} {p : Point}
    (hgrid : ∀ e ∈ old, GridLong e) (hsup : SupportedHalves old extra)
    (hp : ¬GridEven p) (hn : (neighbors (old ∪ extra) p).Nonempty) :
    ∃ f ∈ old, inInterior p f = true := by
  obtain ⟨q,hq⟩ := hn
  obtain ⟨e,he,hi⟩ := mem_neighbors_iff.mp hq
  have hpEnds : e.1 = p ∨ e.2 = p := hi.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  rcases Finset.mem_union.mp he with he | he
  · exact False.elim (hp (hpEnds.elim
      (fun heq => heq ▸ (hgrid _ he).1)
      (fun heq => heq ▸ gridLong_end_even (hgrid _ he))))
  · obtain ⟨a,d,hag,hd,rfl,hmem,_⟩ := hsup _ he
    unfold halfSegment at hpEnds
    have htip : p = extend a d 1 := by
      rcases segment_incident a (extend a d 1) with ha | ha <;>
        rcases hpEnds with heq | heq
      · exact False.elim (hp (by rw [← heq, ha.1]; exact hag))
      · exact heq.symm.trans ha.2
      · exact heq.symm.trans ha.2
      · exact False.elim (hp (by rw [← heq, ha.1]; exact hag))
    exact ⟨halfBlocker a d,hmem,by rw [htip]; exact half_tip_inInterior_blocker hd⟩

theorem interior_clashes_full {p d : Point} {f : Segment}
    (h : inInterior p f = true) : clashes (fullSegment (p,d)) f = true := by
  rcases fullSegment_start_incident p d with hp | hp <;> simp [clashes,hp,h]

theorem coupling_freeMoves {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) : freeMoves (old ∪ extra) = freeMoves old := by
  refine freeMoves_union_eq h.mono h.accepted (grid := GridEven) ?_ hex ?_ ?_
  · intro p d hm
    obtain ⟨q,hq,_⟩ := mem_proposals_iff.mp hm
    obtain ⟨e,he,⟨hp,_⟩ | ⟨hp,_⟩⟩ := mem_neighbors_iff.mp (show q ∈ neighbors old p by simp [hq])
    · exact hp ▸ (h.grid _ he).1
    · exact hp ▸ gridLong_end_even (h.grid _ he)
  · intro p d hpg hm
    obtain ⟨q,hq,_⟩ := mem_proposals_iff.mp hm
    obtain ⟨f,hf,hi⟩ := offgrid_interior h.grid hsup hpg ⟨q,by simp [hq]⟩
    exact ⟨f,hf,interior_clashes_full hi⟩
  · intro e he f hf
    obtain ⟨p,d,hpg,hd,rfl,hmem,_⟩ := hsup _ hf
    exact gridLong_clashes_half_of_blocker_free hpg hd (freeMoves_gridLong h.grid he)
      ((mem_freeMoves_iff.mp he).2 _ hmem)

theorem diag_of_non_axial {d : Point} (hv : validUnitStep d)
    (hx : d.1 ≠ 0) (hy : d.2 ≠ 0) : DiagonalStep d := by
  obtain ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,_⟩ := hv
  exact ⟨by omega, by omega⟩

theorem half_shape {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) {f : Segment}
    (hf : f ∈ rawHalves (old ∪ extra) (freeMoves old)) :
    ∃ p d, GridEven p ∧ DiagonalStep d ∧ f = halfSegment p d ∧
      (neighbors old p).Nonempty ∧ axial = true := by
  obtain ⟨p,d,hm,⟨hx,hy,_,hfits⟩,rfl⟩ := mem_rawHalves_iff.mp hf
  obtain ⟨q,hq,hd⟩ := mem_proposals_iff.mp hm
  have hg : GridEven p := by
    by_contra hn
    obtain ⟨e,he,hi⟩ := offgrid_interior h.grid hsup hn ⟨q,by simp [hq]⟩
    have hh := hfits e (Finset.mem_union_left _ (Finset.mem_union_left _ he))
    simp [shortFits,hi] at hh
  obtain ⟨hqold,hempty⟩ := (hex p q hg).mp hq
  obtain ⟨e,he,hi⟩ := mem_neighbors_iff.mp (show q ∈ neighbors old p by simp [hqold])
  obtain ⟨hv,haxis,_,_⟩ := parent_axes_and_direction (h.grid _ he) hi hd
  have hax : axis e := by
    by_contra hn
    exact (haxis.mpr hn).elim hx hy
  exact ⟨p,d,hg,diag_of_non_axial hv hx hy,rfl,⟨q,by simp [hqold]⟩,
    (h.fresh p q hqold hempty e he hi).1.mp hax⟩

theorem rawHalves_no_mutual {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) :
    withoutMutualClashes (rawHalves (old ∪ extra) (freeMoves old)) =
      rawHalves (old ∪ extra) (freeMoves old) := by
  unfold withoutMutualClashes
  apply Finset.filter_true_of_mem
  intro e he f hf hne
  obtain ⟨p,d,hp,hd,rfl,_,_⟩ := half_shape h hex hsup he
  obtain ⟨q,v,hq,hv,rfl,_,_⟩ := half_shape h hex hsup hf
  exact clashes_halfSegment_eq_false hp hd hq hv hne.symm

theorem third_added_coupling {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) :
    added true (old ∪ extra) = freeMoves old ∪ rawHalves (old ∪ extra) (freeMoves old) := by
  simp only [third_added_eq, coupling_freeMoves h hex hsup, freeMoves_withoutMutualClashes h,
    rawHalves_no_mutual h hex hsup]

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

theorem halfSegment_eq_segment (p d : Point) : halfSegment p d = segment p (extend p d 1) := rfl

theorem true_even_move_data {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    {p q d : Point} (hpg : GridEven p) (hq : neighbors (old ∪ extra) p = {q})
    (hd : d ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2))) :
    neighbors old p = {q} ∧ (p,d) ∈ proposals old ∧ validUnitStep d ∧
      extend p d 2 ≠ q ∧ extend p d 1 ≠ q := by
  obtain ⟨hqold,_⟩ := (hex p q hpg).mp hq
  obtain ⟨e,he,hi⟩ := mem_neighbors_iff.mp (show q ∈ neighbors old p by simp [hqold])
  obtain ⟨hv,_,h2,h1⟩ := parent_axes_and_direction (h.grid _ he) hi hd
  exact ⟨hqold,mem_proposals_iff.mpr ⟨q,hqold,hd⟩,hv,h2,h1⟩

theorem full_not_old {old : Finset Segment} {p q d : Point}
    (hq : neighbors old p = {q}) (hne : extend p d 2 ≠ q) : fullSegment (p,d) ∉ old := by
  intro he
  exact hne (Finset.mem_singleton.mp (hq ▸ mem_neighbors_segment he))

theorem half_not_old {old : Finset Segment} {p q d : Point}
    (hq : neighbors old p = {q}) (hne : extend p d 1 ≠ q) : halfSegment p d ∉ old := by
  intro he
  exact hne (Finset.mem_singleton.mp (hq ▸ mem_neighbors_segment he))

theorem not_free_crossing {old : Finset Segment} {p d : Point}
    (hL : ∀ e ∈ old, GridLong e) (heL : GridLong (fullSegment (p,d)))
    (hm : (p,d) ∈ proposals old) (hnold : fullSegment (p,d) ∉ old)
    (hnfree : fullSegment (p,d) ∉ freeMoves old) :
    ∃ f ∈ old, crosses (fullSegment (p,d)) f = true := by
  classical
  by_contra! hc
  apply hnfree
  refine mem_freeMoves_iff.mpr ⟨⟨p,d,hm,rfl⟩,?_⟩
  intro f hf
  have hne : fullSegment (p,d) ≠ f := fun he => hnold (he.symm ▸ hf)
  rw [gridLong_clashes heL (hL f hf)]
  simp [hne, Bool.eq_false_of_not_eq_true (hc f hf)]

theorem new_half_supported {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) :
    SupportedHalves old (rawHalves (old ∪ extra) (freeMoves old)) := by
  intro e he
  obtain ⟨p,d,hm,⟨hx,hy,hnfree,hfit⟩,rfl⟩ := mem_rawHalves_iff.mp he
  obtain ⟨q,hq,hd⟩ := mem_proposals_iff.mp hm
  have hg : GridEven p := by
    by_contra hn
    obtain ⟨f,hf,hi⟩ := offgrid_interior h.grid hsup hn ⟨q,by simp [hq]⟩
    have hh := hfit f (Finset.mem_union_left _ (Finset.mem_union_left _ hf))
    simp [shortFits,hi] at hh
  obtain ⟨hqold,hmold,hv,h2,_⟩ := true_even_move_data h hex hg hq hd
  have hdiag := diag_of_non_axial hv hx hy
  obtain ⟨f,hf,hcross⟩ := not_free_crossing h.grid
    (gridLong_fullSegment hg hv.1 hv.2.1 hv.2.2) hmold (full_not_old hqold h2) hnfree
  have hblock := gridLong_crosses_fullSegment_blocker hg hdiag (h.grid _ hf) hcross
  exact ⟨p,d,hg,hdiag,rfl,hblock ▸ hf,⟨q,by simp [hqold]⟩⟩

theorem branchDirections_nonempty (x y : ℤ) : (branchDirections x y).Nonempty := by
  unfold branchDirections
  split
  · exact ⟨(1,y),by simp⟩
  · split
    · exact ⟨(x,1),by simp⟩
    · exact ⟨(x,0),by simp⟩

theorem true_even_exposure_retires {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) {p q : Point} (hp : GridEven p)
    (hq : neighbors (old ∪ extra) p = {q}) :
    ∀ r, neighbors ((old ∪ extra) ∪ added true (old ∪ extra)) p ≠ {r} := by
  obtain ⟨d,hd⟩ := branchDirections_nonempty (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2))
  obtain ⟨hqold,hm,hv,h2,h1⟩ := true_even_move_data h hex hp hq hd
  have hnew := third_added_coupling h hex hsup
  have hmono : old ∪ extra ⊆ (old ∪ extra) ∪ added true (old ∪ extra) := by
    intro e he
    exact Finset.mem_union_left _ he
  by_cases hfree : fullSegment (p,d) ∈ freeMoves old
  · apply no_exposure_after_insert hmono hq _ h2
    rw [hnew]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ hfree)
  · obtain ⟨f,hf,hcross⟩ := not_free_crossing h.grid
      (gridLong_fullSegment hp hv.1 hv.2.1 hv.2.2) hm (full_not_old hqold h2) hfree
    have hnax := (crossing_nonaxial (gridLong_fullSegment hp hv.1 hv.2.1 hv.2.2) (h.grid _ hf) hcross).1
    have hx : d.1 ≠ 0 := fun hh => hnax ((fullSegment_axis p d).mpr (Or.inl hh))
    have hy : d.2 ≠ 0 := fun hh => hnax ((fullSegment_axis p d).mpr (Or.inr hh))
    have hdiag := diag_of_non_axial hv hx hy
    have hraw : halfSegment p d ∈ rawHalves (old ∪ extra) (freeMoves old) := by
      refine mem_rawHalves_iff.mpr ⟨p,d,mem_proposals_iff.mpr ⟨q,hq,hd⟩,⟨hx,hy,hfree,?_⟩,rfl⟩
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact shortFits_gridLong hp hdiag (h.grid _ hf)
        · obtain ⟨a,v,hag,hv',rfl,_,_⟩ := hsup _ hf
          have hne : halfSegment p d ≠ halfSegment a v := by
            intro he
            exact half_not_old hq h1 (Finset.mem_union_right _ (he.symm ▸ hf))
          exact shortFits_halfSegment hp hdiag hag hv' hne
      · exact shortFits_gridLong hp hdiag (freeMoves_gridLong h.grid hf)
    apply no_exposure_after_insert hmono hq _ h1
    rw [hnew]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hraw)

theorem supported_no_neighbors_at_empty {old extra : Finset Segment} {p : Point}
    (hsup : SupportedHalves old extra) (hp : GridEven p) (hempty : neighbors old p = ∅) :
    neighbors extra p = ∅ := by
  by_contra hne
  obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨f,hf,hi⟩ := mem_neighbors_iff.mp hq
  obtain ⟨a,d,ha,hd,rfl,_,hn⟩ := hsup _ hf
  have htip : ¬GridEven (extend a d 1) := halfTip_not_gridEven ha hd
  have hpeq : p = a := by
    rcases segment_incident a (extend a d 1) with ha' | ha' <;>
      rcases hi with hi | hi
    · exact hi.1.symm.trans ha'.1
    · exact False.elim (htip (by rw [← ha'.2]; change GridEven (halfSegment a d).2; rwa [hi.1]))
    · exact False.elim (htip (by rw [← ha'.2]; change GridEven (halfSegment a d).1; rwa [hi.1]))
    · exact hi.1.symm.trans ha'.1
  subst p
  simp [hempty] at hn

theorem coupled_step {previous old extra : Finset Segment} {axial : Bool} {color : ℤ}
    (h : FullPhase previous old axial color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) :
    let extraNext := extra ∪ rawHalves (old ∪ extra) (freeMoves old)
    let next := old ∪ freeMoves old
    ((old ∪ extra) ∪ added true (old ∪ extra)) = next ∪ extraNext ∧
      FreshCoupling old next extraNext ∧ SupportedHalves next extraNext := by
  dsimp
  have hEq : (old ∪ extra) ∪ added true (old ∪ extra) =
      (old ∪ freeMoves old) ∪ (extra ∪ rawHalves (old ∪ extra) (freeMoves old)) := by
    rw [third_added_coupling h hex hsup]
    ac_rfl
  have hnew := new_half_supported h hex hsup
  refine ⟨hEq,?_,?_⟩
  · intro p q hp
    apply fresh_exposure_step
    · rw [← hEq]
      intro e he
      exact Finset.mem_union_left _ he
    · intro hE
      rw [neighbors_union, supported_no_neighbors_at_empty hsup hp hE,
        supported_no_neighbors_at_empty hnew hp hE, Finset.empty_union]
    · intro r hr
      rw [← hEq]
      exact true_even_exposure_retires h hex hsup hp hr
  · intro e he
    have hOld : e ∈ extra ∨ e ∈ rawHalves (old ∪ extra) (freeMoves old) := Finset.mem_union.mp he
    have hData := hOld.elim (hsup e) (hnew e)
    obtain ⟨p,d,hp,hd,hf,hm,hn⟩ := hData
    obtain ⟨q,hq⟩ := hn
    exact ⟨p,d,hp,hd,hf,Finset.mem_union_left _ hm,⟨q,neighbors_mono
      (fun _ hx => Finset.mem_union_left _ hx) p hq⟩⟩

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

theorem coupled_pattern (n : ℕ) :
    ∃ extra, pattern true (n+1) = pattern false (n+1) ∪ extra ∧
      FreshCoupling (pattern false n) (pattern false (n+1)) extra ∧
      SupportedHalves (pattern false (n+1)) extra := by
  induction n with
  | zero =>
    refine ⟨∅,by simp [pattern],?_,?_⟩
    · intro p q _
      simp [pattern, neighbors]
    · intro e he
      simp at he
  | succ n ih =>
    obtain ⟨extra,hEq,hFresh,hSup⟩ := ih
    have hPhase := second_fullPhase n
    obtain ⟨hStep,hFresh',hSup'⟩ := coupled_step hPhase hFresh hSup
    refine ⟨extra ∪ rawHalves (pattern false (n+1) ∪ extra) (freeMoves (pattern false (n+1))), ?_⟩
    rw [show pattern true (n+1+1) = pattern true (n+1) ∪ added true (pattern true (n+1)) by rfl,
      hEq,hStep,show pattern false (n+1+1) =
        pattern false (n+1) ∪ added false (pattern false (n+1)) by rfl,second_added_eq_free hPhase]
    exact ⟨rfl,hFresh',hSup'⟩

theorem rawHalves_empty_if_diag {previous old extra : Finset Segment} {color : ℤ}
    (h : FullPhase previous old false color) (hex : FreshCoupling previous old extra)
    (hsup : SupportedHalves old extra) :
    rawHalves (old ∪ extra) (freeMoves old) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨_,_,_,_,_,_,hn⟩ := half_shape h hex hsup hf
  exact Bool.noConfusion hn

theorem same_even_counts (n : ℕ) : count true (2*n+2) = count false (2*n+2) := by
  obtain ⟨extra,hEq,hFresh,hSup⟩ := coupled_pattern (2*n)
  have hPhase := second_fullPhase (2*n)
  have hDiag : FullPhase (pattern false (2*n)) (pattern false (2*n+1)) false (roundColor (2*n)) :=
    roundAxial_even n ▸ hPhase
  have hHalf := rawHalves_empty_if_diag hDiag hFresh hSup
  have hFull := coupling_freeMoves hPhase hFresh hSup
  have hAdded := third_added_coupling hPhase hFresh hSup
  rw [hHalf,Finset.union_empty] at hAdded
  rw [second_count_succ, count, show 2*n+2-1 = 2*n+1 by omega]
  change (pattern true (2*n+1) ∪ added true (pattern true (2*n+1))).card -
    (pattern true (2*n+1)).card = _
  rw [hEq, hAdded, ← hFull, Finset.card_union_of_disjoint (disjoint_freeMoves _)]
  omega

theorem infinite_common_counts_of_unbounded_even
    (h : ∀ bound : ℕ, ∃ n, bound < count false (2*n+2)) :
    (Set.range (count true) ∩ Set.range (count false)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  intro hb
  obtain ⟨bound,hbound⟩ := hb
  obtain ⟨n,hn⟩ := h bound
  have hm : count false (2*n+2) ∈ Set.range (count true) ∩ Set.range (count false) :=
    ⟨⟨2*n+2,same_even_counts n⟩,⟨2*n+2,rfl⟩⟩
  exact (not_le_of_gt hn) (hbound hm)

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def potential (p : Point) : ℤ := p.1 + p.2

def PotentialProfile (old : Finset Segment) (A D : ℤ) : Prop :=
  ∀ e ∈ old, (axis e → potential e.1 ≤ A ∧ potential e.2 ≤ A) ∧
    (¬axis e → potential e.1 ≤ D ∧ potential e.2 ≤ D)

theorem potential_profile_point {old : Finset Segment} {A D : ℤ} {p q : Point}
    (h : PotentialProfile old A D) (hq : q ∈ neighbors old p) :
    potential p ≤ max A D := by
  obtain ⟨e,he,hi⟩ := mem_neighbors_iff.mp hq
  by_cases hax : axis e
  · obtain ⟨h₁,h₂⟩ := (h e he).1 hax
    rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h₁.trans (le_max_left _ _)
    · exact h₂.trans (le_max_left _ _)
  · obtain ⟨h₁,h₂⟩ := (h e he).2 hax
    rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h₁.trans (le_max_right _ _)
    · exact h₂.trans (le_max_right _ _)

theorem potential_extend_bound {p d : Point} (hd : validUnitStep d) :
    (axisStep d → potential (extend p d 2) ≤ potential p + 2) ∧
    potential (extend p d 2) ≤ potential p + 4 := by
  obtain ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,_⟩ := hd
  constructor
  · rintro (h | h) <;> unfold potential extend <;> simp only [Prod.fst, Prod.snd] <;> omega
  · unfold potential extend
    simp only [Prod.fst, Prod.snd]
    omega

theorem potential_full_endpoints {p d : Point} {B : ℤ}
    (hp : potential p ≤ B) (ht : potential (extend p d 2) ≤ B) :
    potential (fullSegment (p,d)).1 ≤ B ∧ potential (fullSegment (p,d)).2 ≤ B := by
  rcases segment_incident p (extend p d 2) with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
  · exact ⟨by rw [fullSegment,h₁]; exact hp,by rw [fullSegment,h₂]; exact ht⟩
  · exact ⟨by rw [fullSegment,h₁]; exact ht,by rw [fullSegment,h₂]; exact hp⟩

theorem new_axial_bound {old : Finset Segment} {A D : ℤ}
    (hgrid : ∀ e ∈ old, GridLong e) (h : PotentialProfile old A D) {e : Segment}
    (he : e ∈ freeMoves old) (ha : axis e) : potential e.1 ≤ D+2 ∧ potential e.2 ≤ D+2 := by
  obtain ⟨p,q,d,parent,_,hpar,hi,rfl,_,hd,haxis,_,_⟩ := mem_freeMoves_start hgrid he
  have hpair := (h parent hpar).2 (haxis.mp ha)
  have hp : potential p ≤ D := by rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩; exacts [hpair.1,hpair.2]
  exact potential_full_endpoints (by omega) (by
    have hb := (potential_extend_bound (p := p) hd).1 ((fullSegment_axis p d).mp ha)
    omega)

theorem new_diagonal_bound {old : Finset Segment} {A D : ℤ}
    (hgrid : ∀ e ∈ old, GridLong e) (h : PotentialProfile old A D) {e : Segment}
    (he : e ∈ freeMoves old) (ha : ¬axis e) : potential e.1 ≤ A+4 ∧ potential e.2 ≤ A+4 := by
  classical
  obtain ⟨p,q,d,parent,_,hpar,hi,rfl,_,hd,haxis,_,_⟩ := mem_freeMoves_start hgrid he
  have ha' : axis parent := by
    by_contra hn
    exact ha (haxis.mpr hn)
  have hpair := (h parent hpar).1 ha'
  have hp : potential p ≤ A := by rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩; exacts [hpair.1,hpair.2]
  exact potential_full_endpoints (by omega) (by
    have hb := (potential_extend_bound (p := p) hd).2
    omega)

theorem profile_advance_axis {previous old : Finset Segment} {A D : ℤ} {color : ℤ}
    (phase : FullPhase previous old false color) (h : PotentialProfile old A D) :
    PotentialProfile (old ∪ added false old) (max A (D+2)) D := by
  rw [second_added_eq_free phase]
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨ha,hd⟩ := h e he
    exact ⟨fun hx => ⟨(ha hx).1.trans (le_max_left _ _),(ha hx).2.trans (le_max_left _ _)⟩,hd⟩
  · obtain ⟨hp,hv,her,_,_,_,hax,_⟩ := freeMoves_phase_spec phase he
    refine ⟨fun ha => ?_,fun hn => False.elim (hn (hax.mpr rfl))⟩
    obtain ⟨h₁,h₂⟩ := new_axial_bound phase.grid h he ha
    exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _)⟩

theorem profile_advance_diag {previous old : Finset Segment} {A D : ℤ} {color : ℤ}
    (phase : FullPhase previous old true color) (h : PotentialProfile old A D) :
    PotentialProfile (old ∪ added false old) A (max D (A+4)) := by
  rw [second_added_eq_free phase]
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨ha,hd⟩ := h e he
    exact ⟨ha,fun hx => ⟨(hd hx).1.trans (le_max_left _ _),(hd hx).2.trans (le_max_left _ _)⟩⟩
  · obtain ⟨hp,hv,her,_,_,_,hax,_⟩ := freeMoves_phase_spec phase he
    refine ⟨fun ha => Bool.noConfusion (hax.mp ha),fun hn => ?_⟩
    obtain ⟨h₁,h₂⟩ := new_diagonal_bound phase.grid h he hn
    exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _)⟩

theorem profile_odd (t : ℕ) :
    PotentialProfile (pattern false (2*t+1)) (6*(t:ℤ)) (6*(t:ℤ)+4) := by
  induction t with
  | zero =>
    intro e he
    have hs : segment (0,0) (2,2) = ((0,0),(2,2)) := rfl
    simp only [Nat.mul_zero, Nat.zero_add, pattern, hs, Finset.mem_singleton] at he
    subst e
    constructor
    · intro ha
      rcases ha with ha | ha <;> contradiction
    · norm_num [potential]
  | succ t ih =>
    have ph₁ := second_fullPhase (2*t)
    have ph₂ := second_fullPhase (2*t+1)
    rw [roundAxial_even] at ph₁
    rw [roundAxial_odd] at ph₂
    have h₁ := profile_advance_axis ph₁ ih
    change PotentialProfile (pattern false (2*t+2)) _ _ at h₁
    rw [max_eq_right (by omega : 6*(t:ℤ) ≤ (6*(t:ℤ)+4)+2)] at h₁
    have h₂ := profile_advance_diag ph₂ h₁
    change PotentialProfile (pattern false (2*t+3)) _ _ at h₂
    rw [max_eq_right (by omega : 6*(t:ℤ)+4 ≤ (6*(t:ℤ)+4+2)+4)] at h₂
    rw [show 2*(t+1)+1 = 2*t+3 by omega]
    convert h₂ using 1 <;> omega

theorem profile_even (t : ℕ) :
    PotentialProfile (pattern false (2*t+2)) (6*(t:ℤ)+6) (6*(t:ℤ)+4) := by
  have ph := second_fullPhase (2*t)
  rw [roundAxial_even] at ph
  have h := profile_advance_axis ph (profile_odd t)
  change PotentialProfile (pattern false (2*t+2)) _ _ at h
  rw [max_eq_right (by omega : 6*(t:ℤ) ≤ (6*(t:ℤ)+4)+2)] at h
  convert h using 1 <;> omega

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def frontierWeight (p : Point) : ℤ := p.1 + p.2

def frontierBound (edges : Finset Segment) (w : ℤ) : Prop :=
  ∀ e ∈ edges, frontierWeight e.1 ≤ w ∧ frontierWeight e.2 ≤ w

def frontierExposed (edges : Finset Segment) (p : Point) : Prop :=
  (neighbors edges p).card = 1

def frontierWest (p : Point) : Point := extend p (-1, 0) 2
def frontierSouth (p : Point) : Point := extend p (0, -1) 2
def frontierSouthWest (p : Point) : Point := extend p (-1, -1) 2

def frontierAxialDirection (d : Point) : Prop :=
  d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)

def frontierDiagonalDirection (d : Point) : Prop :=
  d = (1, 1) ∨ d = (1, -1) ∨ d = (-1, 1) ∨ d = (-1, -1)

private theorem frontier_incident_cases {a b p q : Point}
    (h : ((segment a b).1 = p ∧ (segment a b).2 = q) ∨
      ((segment a b).2 = p ∧ (segment a b).1 = q)) :
    (a = p ∧ b = q) ∨ (b = p ∧ a = q) := by
  unfold segment at h
  split at h
  · exact h
  · exact h.elim Or.inr Or.inl

private theorem frontier_neighbor_reverse {edges : Finset Segment} {p q : Point}
    (h : segment q p ∈ edges) : q ∈ neighbors edges p := by
  rcases segment_incident q p with hp | hp
  · exact mem_neighbors_iff.mpr ⟨_, h, Or.inr ⟨hp.2, hp.1⟩⟩
  · exact mem_neighbors_iff.mpr ⟨_, h, Or.inl ⟨hp.2, hp.1⟩⟩

private theorem frontier_predecessor_of_move {m : ℤ}
    {p q a d : Point} (hsource : frontierWeight a ≤ m) (hp : m < frontierWeight p)
    (h : ((fullSegment (a, d)).1 = p ∧ (fullSegment (a, d)).2 = q) ∨
      ((fullSegment (a, d)).2 = p ∧ (fullSegment (a, d)).1 = q)) :
    extend a d 2 = p ∧ a = q := by
  rcases frontier_incident_cases (a := a) (b := extend a d 2) h with h | h
  · rw [← h.1] at hp
    omega
  · exact h

private theorem frontier_no_old_incident {old : Finset Segment} {m : ℤ} {p q : Point}
    (hb : frontierBound old m) (hp : m < frontierWeight p) : q ∉ neighbors old p := by
  intro h
  obtain ⟨e, he, h | h⟩ := mem_neighbors_iff.mp h
  · have hh := (hb e he).1
    rw [h.1] at hh
    omega
  · have hh := (hb e he).2
    rw [h.1] at hh
    omega

theorem frontier_neighbors_axial {old new : Finset Segment} {m : ℤ} {p q : Point}
    (hb : frontierBound old m) (hp : frontierWeight p = m + 2)
    (hsource : ∀ e ∈ new, ∃ a d, e = fullSegment (a,d) ∧ frontierAxialDirection d ∧
      frontierWeight a ≤ m ∧ frontierExposed old a)
    (heast : ∀ a, frontierWeight a = m → frontierExposed old a →
      fullSegment (a, (1, 0)) ∈ new)
    (hnorth : ∀ a, frontierWeight a = m → frontierExposed old a →
      fullSegment (a, (0, 1)) ∈ new) :
    q ∈ neighbors (old ∪ new) p ↔
      (q = frontierWest p ∧ frontierExposed old q) ∨
      (q = frontierSouth p ∧ frontierExposed old q) := by
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := mem_neighbors_iff.mp h
    rcases Finset.mem_union.mp he with he | he
    · exact False.elim (frontier_no_old_incident (p := p) (q := q) hb (by omega)
        (mem_neighbors_iff.mpr ⟨e, he, h⟩))
    obtain ⟨a, d, rfl, hd, ha, hs⟩ := hsource e he
    obtain ⟨htip, rfl⟩ := frontier_predecessor_of_move (p := p) (q := q) ha (by omega) h
    have hmax : frontierWeight (extend a d 2) = m + 2 := by rw [htip, hp]
    rcases hd with rfl | rfl | rfl | rfl
    · left
      refine ⟨?_, hs⟩
      rw [← htip]
      apply Prod.ext <;> simp [frontierWest, extend]
    · simp [frontierWeight, extend] at hmax ha
      omega
    · right
      refine ⟨?_, hs⟩
      rw [← htip]
      apply Prod.ext <;> simp [frontierSouth, extend]
    · simp [frontierWeight, extend] at hmax ha
      omega
  · rintro (⟨rfl, hs⟩ | ⟨rfl, hs⟩)
    · have hm : frontierWeight (frontierWest p) = m := by
        simp [frontierWeight, frontierWest, extend] at hp ⊢
        omega
      have hn := heast _ hm hs
      have htip : extend (frontierWest p) (1, 0) 2 = p := by
        apply Prod.ext <;> simp [frontierWest, extend]
      unfold fullSegment at hn
      rw [htip] at hn
      exact frontier_neighbor_reverse (Finset.mem_union_right old hn)
    · have hm : frontierWeight (frontierSouth p) = m := by
        simp [frontierWeight, frontierSouth, extend] at hp ⊢
        omega
      have hn := hnorth _ hm hs
      have htip : extend (frontierSouth p) (0, 1) 2 = p := by
        apply Prod.ext <;> simp [frontierSouth, extend]
      unfold fullSegment at hn
      rw [htip] at hn
      exact frontier_neighbor_reverse (Finset.mem_union_right old hn)

theorem frontier_neighbors_diagonal {old new : Finset Segment} {m : ℤ} {p q : Point}
    (hb : frontierBound old m) (hp : frontierWeight p = m + 4)
    (hsource : ∀ e ∈ new, ∃ a d, e = fullSegment (a,d) ∧ frontierDiagonalDirection d ∧
      frontierWeight a ≤ m ∧ frontierExposed old a)
    (hne : ∀ a, frontierWeight a = m → frontierExposed old a →
      fullSegment (a, (1, 1)) ∈ new) :
    q ∈ neighbors (old ∪ new) p ↔ q = frontierSouthWest p ∧ frontierExposed old q := by
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := mem_neighbors_iff.mp h
    rcases Finset.mem_union.mp he with he | he
    · exact False.elim (frontier_no_old_incident (p := p) (q := q) hb (by omega)
        (mem_neighbors_iff.mpr ⟨e, he, h⟩))
    obtain ⟨a, d, rfl, hd, ha, hs⟩ := hsource e he
    obtain ⟨htip, rfl⟩ := frontier_predecessor_of_move (p := p) (q := q) ha (by omega) h
    have hmax : frontierWeight (extend a d 2) = m + 4 := by rw [htip, hp]
    rcases hd with rfl | rfl | rfl | rfl
    · refine ⟨?_, hs⟩
      rw [← htip]
      apply Prod.ext <;> simp [frontierSouthWest, extend]
    all_goals simp [frontierWeight, extend] at hmax ha
    all_goals omega
  · rintro ⟨rfl, hs⟩
    have hm : frontierWeight (frontierSouthWest p) = m := by
      simp [frontierWeight, frontierSouthWest, extend] at hp ⊢
      omega
    have hn := hne _ hm hs
    have htip : extend (frontierSouthWest p) (1, 1) 2 = p := by
      apply Prod.ext <;> simp [frontierSouthWest, extend]
    unfold fullSegment at hn
    rw [htip] at hn
    exact frontier_neighbor_reverse (Finset.mem_union_right old hn)

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

theorem frontier_full_east (p : Point) :
    fullSegment (p, (1, 0)) = (p, extend p (1, 0) 2) := by
  have h : p.1 < (extend p (1, 0) 2).1 := by
    simp [extend]
  simp [fullSegment, segment, h]

theorem frontier_full_north (p : Point) :
    fullSegment (p, (0, 1)) = (p, extend p (0, 1) 2) := by
  have hx : p.1 = (extend p (0, 1) 2).1 := by
    simp [extend]
  have hy : p.2 ≤ (extend p (0, 1) 2).2 := by
    simp [extend]
  simp [fullSegment, segment, hx, hy]

theorem frontier_full_northeast (p : Point) :
    fullSegment (p, (1, 1)) = (p, extend p (1, 1) 2) := by
  have h : p.1 < (extend p (1, 1) 2).1 := by
    simp [extend]
  simp [fullSegment, segment, h]

private theorem frontier_east_gridLong {p : Point} (hp : GridEven p) :
    GridLong (fullSegment (p, (1, 0))) := by
  rw [frontier_full_east]
  exact ⟨hp, Or.inr (Or.inl rfl)⟩

private theorem frontier_north_gridLong {p : Point} (hp : GridEven p) :
    GridLong (fullSegment (p, (0, 1))) := by
  rw [frontier_full_north]
  exact ⟨hp, Or.inl rfl⟩

private theorem frontier_northeast_gridLong {p : Point} (hp : GridEven p) :
    GridLong (fullSegment (p, (1, 1))) := by
  rw [frontier_full_northeast]
  exact ⟨hp, Or.inr (Or.inr (Or.inl rfl))⟩

private theorem frontier_free_of_no_cross {e f : Segment} {w : ℤ}
    (he : GridLong e) (hf : GridLong f) (hfw : frontierWeight f.2 ≤ w)
    (hew : w < frontierWeight e.2) (hc : crosses e f = false) : clashes e f = false := by
  have hd : e ≠ f := by
    rintro rfl
    omega
  rw [gridLong_clashes he hf, hc]
  simp [hd]

theorem frontier_east_noClash {p : Point} {f : Segment} {w : ℤ}
    (hp : GridEven p) (hm : frontierWeight p = w) (hf : GridLong f)
    (hfw : frontierWeight f.2 ≤ w) : clashes (fullSegment (p, (1, 0))) f = false := by
  have he := frontier_east_gridLong hp
  apply frontier_free_of_no_cross he hf hfw
  · rw [frontier_full_east]
    simp [frontierWeight, extend] at hm ⊢
    omega
  · by_contra h
    obtain ⟨x, y, ⟨hr, _⟩ | ⟨hf', _⟩⟩ :=
      gridLong_crosses_config he hf (Bool.eq_true_of_not_eq_false h)
    · have h' := congrArg (fun e : Segment => e.2.2 - e.1.2) hr
      rw [frontier_full_east] at h'
      simp [risingDiagonal, extend] at h'
    · have h' := congrArg (fun e : Segment => e.2.2 - e.1.2) hf'
      rw [frontier_full_east] at h'
      simp [fallingDiagonal, extend] at h'

theorem frontier_north_noClash {p : Point} {f : Segment} {w : ℤ}
    (hp : GridEven p) (hm : frontierWeight p = w) (hf : GridLong f)
    (hfw : frontierWeight f.2 ≤ w) : clashes (fullSegment (p, (0, 1))) f = false := by
  have he := frontier_north_gridLong hp
  apply frontier_free_of_no_cross he hf hfw
  · rw [frontier_full_north]
    simp [frontierWeight, extend] at hm ⊢
    omega
  · by_contra h
    obtain ⟨x, y, ⟨hr, _⟩ | ⟨hf', _⟩⟩ :=
      gridLong_crosses_config he hf (Bool.eq_true_of_not_eq_false h)
    · have h' := congrArg (fun e : Segment => e.2.1 - e.1.1) hr
      rw [frontier_full_north] at h'
      simp [risingDiagonal, extend] at h'
    · have h' := congrArg (fun e : Segment => e.2.1 - e.1.1) hf'
      rw [frontier_full_north] at h'
      simp [fallingDiagonal, extend] at h'

theorem frontier_northeast_noClash {p : Point} {f : Segment} {w : ℤ}
    (hp : GridEven p) (hm : frontierWeight p = w) (hf : GridLong f)
    (hfw : frontierWeight f.2 ≤ w) : clashes (fullSegment (p, (1, 1))) f = false := by
  have he := frontier_northeast_gridLong hp
  apply frontier_free_of_no_cross he hf hfw
  · rw [frontier_full_northeast]
    simp [frontierWeight, extend] at hm ⊢
    omega
  · by_contra h
    obtain ⟨x, y, ⟨hr, hfall⟩ | ⟨hf', _⟩⟩ :=
      gridLong_crosses_config he hf (Bool.eq_true_of_not_eq_false h)
    · have h' := congrArg (fun e : Segment => frontierWeight e.1) hr
      rw [frontier_full_northeast] at h'
      rw [hfall] at hfw
      simp [risingDiagonal, fallingDiagonal, frontierWeight] at h' hfw hm
      omega
    · have h' := congrArg (fun e : Segment => e.2.2 - e.1.2) hf'
      rw [frontier_full_northeast] at h'
      simp [fallingDiagonal, extend] at h'

private theorem gridEven_of_exposed_frontier {old : Finset Segment} {p q : Point}
    (hgrid : ∀ e ∈ old, GridLong e) (hn : neighbors old p = {q}) : GridEven p := by
  have hn' : q ∈ neighbors old p := by simp [hn]
  obtain ⟨e, he, hp | hp⟩ := mem_neighbors_iff.mp hn'
  · exact hp.1 ▸ (hgrid e he).1
  · exact hp.1 ▸ gridLong_end_even (hgrid e he)

theorem frontier_accept_east_north {old : Finset Segment} {p : Point} {w : ℤ}
    (hgrid : ∀ e ∈ old, GridLong e) (hbound : frontierBound old w)
    (haccepted : added false old = freeMoves old) (hm : frontierWeight p = w)
    (hn : neighbors old p = {frontierSouthWest p}) :
    fullSegment (p, (1, 0)) ∈ added false old ∧ fullSegment (p, (0, 1)) ∈ added false old := by
  have hp := gridEven_of_exposed_frontier hgrid hn
  have hx : p.1 - (frontierSouthWest p).1 = 2 := by
    simp [frontierSouthWest, extend]
  have hy : p.2 - (frontierSouthWest p).2 = 2 := by
    simp [frontierSouthWest, extend]
  have hsign : Int.sign (2 : ℤ) = 1 := by decide
  rw [haccepted]
  constructor
  · refine mem_freeMoves_iff.mpr ⟨⟨p, _, mem_proposals_iff.mpr ⟨_, hn, ?_⟩, rfl⟩, ?_⟩
    · simp [hx, hy, hsign, branchDirections]
    · exact fun f hf => frontier_east_noClash hp hm (hgrid f hf) (hbound f hf).2
  · refine mem_freeMoves_iff.mpr ⟨⟨p, _, mem_proposals_iff.mpr ⟨_, hn, ?_⟩, rfl⟩, ?_⟩
    · simp [hx, hy, hsign, branchDirections]
    · exact fun f hf => frontier_north_noClash hp hm (hgrid f hf) (hbound f hf).2

theorem frontier_accept_northeast {old : Finset Segment} {p : Point} {w : ℤ}
    (hgrid : ∀ e ∈ old, GridLong e) (hbound : frontierBound old w)
    (haccepted : added false old = freeMoves old) (hm : frontierWeight p = w)
    (hn : neighbors old p = {frontierWest p} ∨ neighbors old p = {frontierSouth p}) :
    fullSegment (p, (1, 1)) ∈ added false old := by
  obtain ⟨q, hq, hr⟩ : ∃ q, neighbors old p = {q} ∧
      (1, 1) ∈ branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2)) := by
    have hsign : Int.sign (2 : ℤ) = 1 := by decide
    rcases hn with hn | hn
    · refine ⟨_, hn, ?_⟩
      have hx : p.1 - (frontierWest p).1 = 2 := by simp [frontierWest, extend]
      have hy : p.2 - (frontierWest p).2 = 0 := by simp [frontierWest, extend]
      simp [hx, hy, hsign, branchDirections]
    · refine ⟨_, hn, ?_⟩
      have hx : p.1 - (frontierSouth p).1 = 0 := by simp [frontierSouth, extend]
      have hy : p.2 - (frontierSouth p).2 = 2 := by simp [frontierSouth, extend]
      simp [hx, hy, hsign, branchDirections]
  have hp := gridEven_of_exposed_frontier hgrid hq
  rw [haccepted]
  exact mem_freeMoves_iff.mpr ⟨⟨p, (1, 1), mem_proposals_iff.mpr ⟨q, hq, hr⟩, rfl⟩,
    fun f hf => frontier_northeast_noClash hp hm (hgrid f hf) (hbound f hf).2⟩

end OMA.S_oeis_a194701

namespace OMA.S_oeis_a194701

def oddFrontierPoint (t : ℕ) (i : ℤ) : Point :=
  (2 + 2 * (t : ℤ) + 2 * i, 2 + 4 * (t : ℤ) - 2 * i)

def evenFrontierPoint (t : ℕ) (i : ℤ) : Point :=
  extend (oddFrontierPoint t i) (0, 1) 2

def frontierBool (edges : Finset Segment) (p : Point) : Bool :=
  decide ((neighbors edges p).card = 1)

theorem frontierBool_eq_true {edges : Finset Segment} {p : Point} :
    frontierBool edges p = true ↔ frontierExposed edges p := by
  simp [frontierBool, frontierExposed]

private theorem frontier_west_ne_south (p : Point) : frontierWest p ≠ frontierSouth p := by
  intro h
  have he := congrArg Prod.fst h
  simp [frontierWest, frontierSouth, extend] at he

theorem frontierBool_of_axial {old next : Finset Segment} {p : Point}
    (h : ∀ q, q ∈ neighbors next p ↔
      (q = frontierWest p ∧ frontierExposed old q) ∨
      (q = frontierSouth p ∧ frontierExposed old q)) :
    frontierBool next p = Bool.xor (frontierBool old (frontierSouth p))
      (frontierBool old (frontierWest p)) := by
  have hw : frontierBool old (frontierWest p) = decide ((neighbors old (frontierWest p)).card = 1) := rfl
  have hs : frontierBool old (frontierSouth p) = decide ((neighbors old (frontierSouth p)).card = 1) := rfl
  rw [hw, hs]
  by_cases hwest : (neighbors old (frontierWest p)).card = 1 <;>
    by_cases hsouth : (neighbors old (frontierSouth p)).card = 1
  · have hset : neighbors next p = {frontierWest p, frontierSouth p} := by
      ext q
      rw [h]
      simp only [Finset.mem_insert, Finset.mem_singleton, frontierExposed]
      constructor
      · exact Or.imp And.left And.left
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hwest⟩
        · exact Or.inr ⟨rfl, hsouth⟩
    simp [frontierBool, hset, hwest, hsouth, Finset.card_pair (frontier_west_ne_south p)]
  · have hset : neighbors next p = {frontierWest p} := by
      ext q
      rw [h]
      simp only [Finset.mem_singleton, frontierExposed]
      constructor
      · rintro (⟨hw', _⟩ | ⟨rfl, hs'⟩)
        · exact hw'
        · exact False.elim (hsouth hs')
      · rintro rfl
        exact Or.inl ⟨rfl, hwest⟩
    simp [frontierBool, hset, hwest, hsouth]
  · have hset : neighbors next p = {frontierSouth p} := by
      ext q
      rw [h]
      simp only [Finset.mem_singleton, frontierExposed]
      constructor
      · rintro (⟨rfl, hw'⟩ | ⟨hs', _⟩)
        · exact False.elim (hwest hw')
        · exact hs'
      · rintro rfl
        exact Or.inr ⟨rfl, hsouth⟩
    simp [frontierBool, hset, hwest, hsouth]
  · have hset : neighbors next p = ∅ := by
      ext q
      rw [h]
      simp only [Finset.notMem_empty, iff_false, frontierExposed]
      rintro (⟨rfl, hw'⟩ | ⟨rfl, hs'⟩)
      · exact hwest hw'
      · exact hsouth hs'
    simp [frontierBool, hset, hwest, hsouth]

theorem frontierBool_of_diagonal {old next : Finset Segment} {p : Point}
    (h : ∀ q, q ∈ neighbors next p ↔ q = frontierSouthWest p ∧ frontierExposed old q) :
    frontierBool next p = frontierBool old (frontierSouthWest p) := by
  by_cases hp : (neighbors old (frontierSouthWest p)).card = 1
  · have he : neighbors next p = {frontierSouthWest p} := by
      ext q
      rw [h]
      simp only [Finset.mem_singleton, frontierExposed]
      exact ⟨And.left, by rintro rfl; exact ⟨rfl, hp⟩⟩
    simp [frontierBool, he, hp]
  · have he : neighbors next p = ∅ := by
      ext q
      rw [h]
      simp only [Finset.notMem_empty, iff_false, frontierExposed]
      rintro ⟨rfl, hn⟩
      exact hp hn
    simp [frontierBool, he, hp]

theorem frontierSouth_evenFrontierPoint (t : ℕ) (i : ℤ) :
    frontierSouth (evenFrontierPoint t i) = oddFrontierPoint t i := by
  apply Prod.ext <;> simp [frontierSouth, evenFrontierPoint, extend]

theorem frontierWest_evenFrontierPoint (t : ℕ) (i : ℤ) :
    frontierWest (evenFrontierPoint t i) = oddFrontierPoint t (i - 1) := by
  apply Prod.ext <;> simp [frontierWest, evenFrontierPoint, oddFrontierPoint, extend] <;> omega

theorem frontierSouthWest_oddFrontierPoint (t : ℕ) (i : ℤ) :
    frontierSouthWest (oddFrontierPoint (t + 1) i) = evenFrontierPoint t i := by
  apply Prod.ext <;> simp [frontierSouthWest, evenFrontierPoint, oddFrontierPoint, extend] <;> omega

theorem frontierBool_row_step {odd even next : Finset Segment} {t : ℕ} {i : ℤ}
    (hax : ∀ q, q ∈ neighbors even (evenFrontierPoint t i) ↔
      (q = frontierWest (evenFrontierPoint t i) ∧ frontierExposed odd q) ∨
      (q = frontierSouth (evenFrontierPoint t i) ∧ frontierExposed odd q))
    (hdiag : ∀ q, q ∈ neighbors next (oddFrontierPoint (t + 1) i) ↔
      q = frontierSouthWest (oddFrontierPoint (t + 1) i) ∧ frontierExposed even q) :
    frontierBool next (oddFrontierPoint (t + 1) i) =
      Bool.xor (frontierBool odd (oddFrontierPoint t i))
        (frontierBool odd (oddFrontierPoint t (i - 1))) := by
  rw [frontierBool_of_diagonal hdiag, frontierSouthWest_oddFrontierPoint,
    frontierBool_of_axial hax, frontierSouth_evenFrontierPoint, frontierWest_evenFrontierPoint]

theorem frontierBool_seed (i : ℤ) :
    frontierBool (pattern false 1) (oddFrontierPoint 0 i) = decide (i = 0) := by
  have hsegment : segment (0, 0) (2, 2) = ((0, 0), (2, 2)) := by decide
  have hpoint : (oddFrontierPoint 0 i = (2, 2)) ↔ i = 0 := by
    simp [oddFrontierPoint, Prod.mk.injEq]
  have hno : oddFrontierPoint 0 i ≠ (0, 0) := by
    simp [oddFrontierPoint, Prod.mk.injEq]
    omega
  by_cases hi : i = 0
  · have hset : neighbors (pattern false 1) (oddFrontierPoint 0 i) = {(0, 0)} := by
      ext q
      rw [mem_neighbors_iff, hpoint.mpr hi]
      simp [pattern, hsegment]
      exact eq_comm
    rw [frontierBool, hset]
    simp [hi]
  · have hset : neighbors (pattern false 1) (oddFrontierPoint 0 i) = ∅ := by
      ext q
      rw [mem_neighbors_iff]
      simp [pattern, hsegment, Ne.symm hno, Ne.symm (mt hpoint.mp hi)]
    rw [frontierBool, hset]
    simp [hi]

theorem frontier_card_of_east {edges : Finset Segment} {t n : ℕ}
    (h : ∀ i : ℕ, i < n → fullSegment (oddFrontierPoint t (i : ℤ), (1, 0)) ∈ edges) :
    n ≤ edges.card := by
  apply Finset.le_card_of_inj_on_range
    (fun i => fullSegment (oddFrontierPoint t (i : ℤ), (1, 0))) h
  intro i _ j _ he
  rw [frontier_full_east, frontier_full_east] at he
  have hx := congrArg (fun e : Segment => e.1.1) he
  simp [oddFrontierPoint] at hx
  omega

end OMA.S_oeis_a194701


namespace DyadicXor

private theorem xor_cancel_middle (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem shift_pow_two (row : Nat → Int → Bool)
    (step : ∀ t i, row (t + 1) i = Bool.xor (row t i) (row t (i - 1)))
    (k t : Nat) (i : Int) :
    row (t + 2^k) i = Bool.xor (row t i) (row t (i - ((2^k : Nat) : Int))) := by
  induction k generalizing t i with
  | zero => simpa using step t i
  | succ k ih =>
      have hpow := Nat.two_pow_succ k
      have hindex : i - ((2^k : Nat) : Int) - ((2^k : Nat) : Int) =
          i - ((2^k + 2^k : Nat) : Int) := by
        rw [← Int.ofNat_add_ofNat]
        omega
      rw [hpow, ← Nat.add_assoc, ih (t + 2^k) i, ih t i, ih t (i - ↑(2^k : Nat)),
        xor_cancel_middle, hindex]

private theorem outside_support (row : Nat → Int → Bool)
    (start : ∀ i, row 0 i = decide (i = 0))
    (step : ∀ t i, row (t + 1) i = Bool.xor (row t i) (row t (i - 1)))
    (t : Nat) (i : Int) (outside : i < 0 ∨ (t : Int) < i) : row t i = false := by
  induction t generalizing i with
  | zero =>
      simp [start, show i ≠ 0 by omega]
  | succ t ih =>
      rw [step, ih i (by omega), ih (i - 1) (by omega), Bool.xor_false]

/-- A row evolved by symmetric difference of the preceding row and its unit shift is full
    at each row indexed by one less than a power of two. -/
theorem row_pow_two_sub_one (row : Nat → Int → Bool)
    (start : ∀ i, row 0 i = decide (i = 0))
    (step : ∀ t i, row (t + 1) i = Bool.xor (row t i) (row t (i - 1)))
    (k : Nat) (i : Int) (hi : 0 ≤ i) (htop : i ≤ ((2^k - 1 : Nat) : Int)) :
    row (2^k - 1) i = true := by
  induction k generalizing i with
  | zero =>
      have hz : i = 0 := by
        simp at htop
        omega
      simpa [hz] using start 0
  | succ k ih =>
      have positive : 0 < (2 : Nat)^k := Nat.two_pow_pos k
      have hp : (2 : Nat)^(k+1) - 1 = (2^k - 1) + 2^k := by
        rw [Nat.two_pow_succ]
        omega
      have hcast : ((2^k - 1 : Nat) : Int) = ((2^k : Nat) : Int) - 1 := by
        exact Int.ofNat_sub (by omega)
      rw [hp, shift_pow_two row step k]
      rw [hp, ← Int.ofNat_add_ofNat, hcast] at htop
      by_cases hlow : i < ((2^k : Nat) : Int)
      · rw [ih i hi (by omega),
          outside_support row start step (2^k - 1) (i - ↑(2^k : Nat)) (by omega), Bool.xor_false]
      · rw [outside_support row start step (2^k - 1) i (by omega),
          ih (i - ↑(2^k : Nat)) (by omega) (by omega), Bool.false_xor]

end DyadicXor


namespace OMA.S_oeis_a194701

theorem frontierBound_of_profile {old : Finset Segment} {A D w : ℤ}
    (h : PotentialProfile old A D) (hA : A ≤ w) (hD : D ≤ w) :
    frontierBound old w := by
  intro e he
  by_cases ha : axis e
  · exact ⟨((h e he).1 ha).1.trans hA, ((h e he).1 ha).2.trans hA⟩
  · exact ⟨((h e he).2 ha).1.trans hD, ((h e he).2 ha).2.trans hD⟩

theorem odd_frontierBound (t : ℕ) :
    frontierBound (pattern false (2*t+1)) (6*(t:ℤ)+4) :=
  frontierBound_of_profile (profile_odd t) (by omega) le_rfl

theorem even_frontierBound (t : ℕ) :
    frontierBound (pattern false (2*t+2)) (6*(t:ℤ)+6) :=
  frontierBound_of_profile (profile_even t) le_rfl (by omega)

theorem full_axial_valid_direction {d : Point} (hv : validUnitStep d) (ha : axisStep d) :
    frontierAxialDirection d := by
  rcases d with ⟨x,y⟩
  rcases hv with ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,hn⟩
  change -1 ≤ x at hx₁
  change x ≤ 1 at hx₂
  change -1 ≤ y at hy₁
  change y ≤ 1 at hy₂
  interval_cases x <;> interval_cases y <;>
    simp [axisStep, frontierAxialDirection] at *

theorem full_diag_valid_direction {d : Point} (hv : validUnitStep d) (ha : ¬axisStep d) :
    frontierDiagonalDirection d := by
  rcases d with ⟨x,y⟩
  rcases hv with ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,hn⟩
  change -1 ≤ x at hx₁
  change x ≤ 1 at hx₂
  change -1 ≤ y at hy₁
  change y ≤ 1 at hy₂
  interval_cases x <;> interval_cases y <;>
    simp [axisStep, frontierDiagonalDirection] at *

theorem free_source_frontier {previous old : Finset Segment} {axial : Bool} {color w : ℤ}
    (h : FullPhase previous old axial color) (hb : frontierBound old w) {e : Segment}
    (he : e ∈ added false old) :
    ∃ p d, e = fullSegment (p,d) ∧
      (if axial then frontierDiagonalDirection d else frontierAxialDirection d) ∧
      frontierWeight p ≤ w ∧ frontierExposed old p := by
  rw [second_added_eq_free h] at he
  obtain ⟨p,q,d,parent,hq,hpar,hi,her,_,hv,_,_,_⟩ := mem_freeMoves_start h.grid he
  have hphase := (freeMoves_phase_spec h he)
  obtain ⟨_,_,_,_,_,_,hAxis,_⟩ := hphase
  have hpw : frontierWeight p ≤ w := by
    rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (hb _ hpar).1
    · exact (hb _ hpar).2
  refine ⟨p,d,her,?_,hpw,by simp [frontierExposed,hq]⟩
  cases axial
  · exact full_axial_valid_direction hv ((fullSegment_axis p d).mp (her ▸ hAxis.mpr rfl))
  · apply full_diag_valid_direction hv
    intro hax
    exact Bool.noConfusion (hAxis.mp (her.symm ▸ (fullSegment_axis p d).mpr hax))

def OddFrontShape (old : Finset Segment) (w : ℤ) : Prop :=
  ∀ p, frontierWeight p = w → frontierExposed old p →
    neighbors old p = {frontierSouthWest p}

def AxialFrontRelation (old next : Finset Segment) (w : ℤ) : Prop :=
  ∀ p, frontierWeight p = w + 2 → ∀ q,
    q ∈ neighbors next p ↔ (q = frontierWest p ∧ frontierExposed old q) ∨
      (q = frontierSouth p ∧ frontierExposed old q)

def DiagonalFrontRelation (old next : Finset Segment) (w : ℤ) : Prop :=
  ∀ p, frontierWeight p = w + 4 → ∀ q,
    q ∈ neighbors next p ↔ q = frontierSouthWest p ∧ frontierExposed old q

theorem odd_shape_seed : OddFrontShape (pattern false 1) 4 := by
  intro p hp hExp
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hExp
  obtain ⟨e,he,hi⟩ := mem_neighbors_iff.mp (show q ∈ neighbors (pattern false 1) p by simp [hq])
  have hs : segment (0,0) (2,2) = ((0,0),(2,2)) := rfl
  simp only [pattern,hs,Finset.mem_singleton] at he
  subst e
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num [frontierWeight] at hp
  · simpa [frontierSouthWest,extend] using hq

theorem axial_relation (t : ℕ)
    (hshape : OddFrontShape (pattern false (2*t+1)) (6*(t:ℤ)+4)) :
    AxialFrontRelation (pattern false (2*t+1)) (pattern false (2*t+2)) (6*(t:ℤ)+4) := by
  have h := second_fullPhase (2*t)
  rw [roundAxial_even] at h
  intro p hp q
  change q ∈ neighbors ((pattern false (2*t+1)) ∪ added false (pattern false (2*t+1))) p ↔ _
  apply frontier_neighbors_axial (odd_frontierBound t) hp
  · intro e he
    simpa using free_source_frontier h (odd_frontierBound t) he
  · intro a ha hExp
    exact (frontier_accept_east_north h.grid (odd_frontierBound t)
      (second_added_eq_free h) ha (hshape a ha hExp)).1
  · intro a ha hExp
    exact (frontier_accept_east_north h.grid (odd_frontierBound t)
      (second_added_eq_free h) ha (hshape a ha hExp)).2

theorem diagonal_relation (t : ℕ)
    (hax : AxialFrontRelation (pattern false (2*t+1)) (pattern false (2*t+2)) (6*(t:ℤ)+4)) :
    DiagonalFrontRelation (pattern false (2*t+2)) (pattern false (2*t+3)) (6*(t:ℤ)+6) := by
  have h := second_fullPhase (2*t+1)
  rw [roundAxial_odd] at h
  intro p hp q
  change q ∈ neighbors ((pattern false (2*t+2)) ∪ added false (pattern false (2*t+2))) p ↔ _
  apply frontier_neighbors_diagonal (even_frontierBound t) hp
  · intro e he
    simpa using free_source_frontier h (even_frontierBound t) he
  · intro a ha hExp
    apply frontier_accept_northeast h.grid (even_frontierBound t) (second_added_eq_free h) ha
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hExp
    have hb' : b ∈ neighbors (pattern false (2*t+2)) a := by simp [hb]
    rcases (hax a (by omega) b).mp hb' with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact Or.inl hb
    · exact Or.inr hb

theorem odd_front_shape (t : ℕ) :
    OddFrontShape (pattern false (2*t+1)) (6*(t:ℤ)+4) := by
  induction t with
  | zero => simpa using odd_shape_seed
  | succ t ih =>
    have hdiag := diagonal_relation t (axial_relation t ih)
    intro p hp hExp
    rw [show 2*(t+1)+1 = 2*t+3 by omega] at hExp ⊢
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hExp
    have hmem : q ∈ neighbors (pattern false (2*t+3)) p := by simp [hq]
    obtain ⟨rfl,_⟩ := (hdiag p (by omega) q).mp hmem
    exact hq

def oddRow (t : ℕ) (i : ℤ) : Bool :=
  frontierBool (pattern false (2*t+1)) (oddFrontierPoint t i)

theorem oddRow_step (t : ℕ) (i : ℤ) :
    oddRow (t+1) i = Bool.xor (oddRow t i) (oddRow t (i-1)) := by
  have hax := axial_relation t (odd_front_shape t)
  have hdiag := diagonal_relation t hax
  unfold oddRow
  rw [show 2*(t+1)+1 = 2*t+3 by omega]
  apply frontierBool_row_step
  · exact hax _ (by simp [evenFrontierPoint,oddFrontierPoint,frontierWeight,extend]; omega)
  · exact hdiag _ (by simp [oddFrontierPoint,frontierWeight]; omega)

theorem dyadic_lower (k : ℕ) (t : ℕ) (ht : t = 2^k-1) :
    2^k ≤ count false (2*t+2) := by
  rw [second_count_succ]
  apply frontier_card_of_east (t := t)
  intro i hi
  have hphase := second_fullPhase (2*t)
  have hbound := odd_frontierBound t
  have hw : frontierWeight (oddFrontierPoint t (i:ℤ)) = 6*(t:ℤ)+4 := by
    simp [oddFrontierPoint,frontierWeight]
    omega
  have hrow : oddRow t (i:ℤ) = true := by
    rw [ht]
    apply DyadicXor.row_pow_two_sub_one oddRow (by simpa [oddRow] using frontierBool_seed)
      oddRow_step k (i:ℤ)
    · omega
    · exact_mod_cast (show i ≤ 2^k-1 by omega)
  have hex : frontierExposed (pattern false (2*t+1)) (oddFrontierPoint t (i:ℤ)) :=
    frontierBool_eq_true.mp hrow
  have hAccept := (frontier_accept_east_north hphase.grid hbound (second_added_eq_free hphase)
    hw (odd_front_shape t _ hw hex)).1
  rwa [second_added_eq_free hphase] at hAccept

theorem unbounded_even_counts (B : ℕ) : ∃ t, B < count false (2*t+2) := by
  have hpow : B < 2^(B+1) := by
    have h := Nat.lt_two_pow_self (n := B+1)
    omega
  exact ⟨2^(B+1)-1, hpow.trans_le (dyadic_lower (B+1) _ rfl)⟩

end OMA.S_oeis_a194701

theorem OMA.solution : type_of% @OMA.S_oeis_a194701.main := by
  exact OMA.S_oeis_a194701.infinite_common_counts_of_unbounded_even
    OMA.S_oeis_a194701.unbounded_even_counts
