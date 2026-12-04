import OMAStatements.S_oeis_a344899

/-
Count the bounded segments on each chord line, following Alexander Sidorenko's
2021 proof for OEIS A344899. For the concurrency step, the rational
determinant relation transfers from a primitive odd root to its square.
-/


open Complex
open scoped ComplexConjugate

namespace A344899

noncomputable def omega (n : ℕ) : ℂ :=
  exp (2 * Real.pi * I / (n : ℂ))

theorem primitive_omega {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (omega n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem vertex_power (n : ℕ) (k : ℕ) :
    exp (2 * Real.pi * I * (k : ℂ) / (n : ℂ)) = omega n ^ k := by
  rw [omega, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem power_eq_iff_mod {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    omega n ^ i = omega n ^ j ↔ i % n = j % n := by
  have hp := primitive_omega hn
  have hfin : IsOfFinOrder (omega n) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hp.pow_eq_one⟩
  simpa only [← hp.eq_orderOf] using (hfin.pow_inj_mod (n := i) (m := j))

theorem omega_unit (n : ℕ) : omega n * conj (omega n) = 1 := by
  have he : 2 * (Real.pi : ℂ) * I / (n : ℂ) =
      ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hnorm : ‖omega n‖ = 1 := by
    rw [omega, he, Complex.norm_exp_ofReal_mul_I]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

theorem power_omega_unit (n k : ℕ) :
    omega n ^ k * conj (omega n ^ k) = 1 := by
  rw [map_pow, ← mul_pow, omega_unit, one_pow]

end A344899



namespace A344899

open Polynomial

private def concurrenceDet {R : Type*} [CommRing R] (p q r x y z : R) : R :=
  x * (q - r) + y * (r - p) + z * (p - q)

private theorem aeval_square_eq_zero {n : ℕ} (hn : 0 < n) (ho : Odd n)
    {u : ℂ} (hu : IsPrimitiveRoot u n) (f : ℚ[X]) (hf : aeval u f = 0) :
    aeval (u ^ 2) f = 0 := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ho
  have hs : IsPrimitiveRoot (u ^ 2) n := hu.pow_of_coprime 2 hcop
  have hmin : minpoly ℚ u = minpoly ℚ (u ^ 2) := by
    rw [← cyclotomic_eq_minpoly_rat hu hn, ← cyclotomic_eq_minpoly_rat hs hn]
  have hd : minpoly ℚ u ∣ f := minpoly.dvd ℚ u hf
  rw [hmin] at hd
  obtain ⟨g, rfl⟩ := hd
  rw [map_mul, minpoly.aeval, zero_mul]

theorem concurrence_of_odd_roots {n : ℕ} (hn : 0 < n) (ho : Odd n)
    {u : ℂ} (hu : IsPrimitiveRoot u n) (i j k l m o : ℕ) {z w : ℂ}
    (h₁ : u ^ i + u ^ j = z + w * (u ^ i * u ^ j))
    (h₂ : u ^ k + u ^ l = z + w * (u ^ k * u ^ l))
    (h₃ : u ^ m + u ^ o = z + w * (u ^ m * u ^ o))
    (h₁₂ : u ^ i * u ^ j ≠ u ^ k * u ^ l)
    (h₂₃ : u ^ k * u ^ l ≠ u ^ m * u ^ o)
    (h₃₁ : u ^ m * u ^ o ≠ u ^ i * u ^ j) : z * w = 1 := by
  let F : ℚ[X] := concurrenceDet
    (X ^ i * X ^ j) (X ^ k * X ^ l) (X ^ m * X ^ o)
    (X ^ i + X ^ j) (X ^ k + X ^ l) (X ^ m + X ^ o)
  have heval (v : ℂ) :
      aeval v F = concurrenceDet
        (v ^ i * v ^ j) (v ^ k * v ^ l) (v ^ m * v ^ o)
        (v ^ i + v ^ j) (v ^ k + v ^ l) (v ^ m + v ^ o) := by
    simp [F, concurrenceDet]
  have hzero : aeval u F = 0 := by
    rw [heval, h₁, h₂, h₃]
    unfold concurrenceDet
    ring
  have hs := aeval_square_eq_zero hn ho hu F hzero
  rw [heval] at hs
  simp only [pow_right_comm u 2] at hs
  let p := u ^ i * u ^ j
  let q := u ^ k * u ^ l
  let r := u ^ m * u ^ o
  have h₁' : (u ^ i)^2 + (u ^ j)^2 = (z + w * p)^2 - 2 * p := by
    rw [← h₁]
    dsimp [p]
    ring
  have h₂' : (u ^ k)^2 + (u ^ l)^2 = (z + w * q)^2 - 2 * q := by
    rw [← h₂]
    dsimp [q]
    ring
  have h₃' : (u ^ m)^2 + (u ^ o)^2 = (z + w * r)^2 - 2 * r := by
    rw [← h₃]
    dsimp [r]
    ring
  rw [h₁', h₂', h₃', ← mul_pow, ← mul_pow, ← mul_pow] at hs
  change concurrenceDet (p^2) (q^2) (r^2)
    ((z + w * p)^2 - 2 * p) ((z + w * q)^2 - 2 * q) ((z + w * r)^2 - 2 * r) = 0 at hs
  have hfactor : 2 * (z * w - 1) * (p - q) * (q - r) * (r - p) = 0 := by
    rw [← hs]
    unfold concurrenceDet
    ring
  have hfactor := (mul_eq_zero.mp hfactor).resolve_right (sub_ne_zero.mpr h₃₁)
  have hfactor := (mul_eq_zero.mp hfactor).resolve_right (sub_ne_zero.mpr h₂₃)
  have hfactor := (mul_eq_zero.mp hfactor).resolve_right (sub_ne_zero.mpr h₁₂)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by norm_num))

end A344899




open scoped ComplexConjugate

namespace A344899

/-- The complex equation of the real line through two distinct points on the unit circle. -/
theorem mem_secant_iff {a b z : ℂ} (hab : a ≠ b)
    (ha : a * conj a = 1) (hb : b * conj b = 1) :
    z ∈ affineSpan ℝ ({a, b} : Set ℂ) ↔ z + (a * b) * conj z = a + b := by
  have hpa : (a * b) * conj a = b := by linear_combination b * ha
  have hpb : (a * b) * conj b = a := by linear_combination a * hb
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul, map_add, map_mul, map_sub, map_one, Complex.conj_ofReal,
      Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (1 - (t : ℂ)) * hpa + (t : ℂ) * hpb
  · intro hz
    have hca : (a * b) * (conj z - conj a) = -(z - a) := by
      linear_combination hz - hpa
    have hcb : (a * b) * (conj b - conj a) = -(b - a) := by
      linear_combination hpb - hpa
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hp : a * b ≠ 0 := by
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      exact mul_ne_zero ha0 hb0
    have hden : conj b - conj a ≠ 0 := by
      rw [← map_sub]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hba
    have hreal : conj ((z - a) / (b - a)) = (z - a) / (b - a) := by
      rw [map_div₀, map_sub, map_sub]
      apply (div_eq_div_iff hden hba).2
      apply mul_left_cancel₀ hp
      linear_combination (b - a) * hca - (z - a) * hcb
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.mp hreal
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module', Complex.real_smul]
    have ht' := (div_eq_iff hba).mp ht
    linear_combination -ht'

/-- The only points of the unit circle on the secant are its endpoints. -/
theorem eq_endpoint_of_mem_secant {a b z : ℂ} (hab : a ≠ b)
    (ha : a * conj a = 1) (hb : b * conj b = 1) (hz : z * conj z = 1)
    (h : z ∈ affineSpan ℝ ({a, b} : Set ℂ)) : z = a ∨ z = b := by
  have hline := (mem_secant_iff hab ha hb).mp h
  have hprod : (z - a) * (z - b) = 0 := by
    linear_combination z * hline - (a * b) * hz
  simpa only [mul_eq_zero, sub_eq_zero] using hprod

private theorem solution_unique {p q s t z w z' w' : ℂ} (hpq : p ≠ q)
    (hp : z + p * w = s) (hq : z + q * w = t)
    (hp' : z' + p * w' = s) (hq' : z' + q * w' = t) : z' = z ∧ w' = w := by
  have h : (q - p) * (w' - w) = 0 := by
    linear_combination hq' - hp' - hq + hp
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hpq.symm))
  exact ⟨by linear_combination hp' - hp - p * hw, hw⟩

private theorem conjugate_secant_equation {p s z w : ℂ}
    (hp : p * conj p = 1) (hs : p * conj s = s) (h : z + p * w = s) :
    conj w + p * conj z = s := by
  have hc := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_mul] at hc
  linear_combination p * hc - conj w * hp + hs

/-- Secants with different endpoint products meet at exactly one point. -/
theorem existsUnique_secant_intersection {a b c d : ℂ} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a * conj a = 1) (hb : b * conj b = 1)
    (hc : c * conj c = 1) (hd : d * conj d = 1) (hprod : a * b ≠ c * d) :
    ∃! z : ℂ, z ∈ affineSpan ℝ ({a, b} : Set ℂ) ∧ z ∈ affineSpan ℝ ({c, d} : Set ℂ) := by
  have equation (u v : ℂ) (hu : u * conj u = 1) (hv : v * conj v = 1) :
      (u * v) * conj (u * v) = 1 ∧ (u * v) * conj (u + v) = u + v := by
    rw [map_mul, map_add]
    exact ⟨by linear_combination (v * conj v) * hu + hv,
      by linear_combination v * hu + u * hv⟩
  obtain ⟨hp, hs⟩ := equation a b ha hb
  obtain ⟨hq, ht⟩ := equation c d hc hd
  set w : ℂ := ((c + d) - (a + b)) / (c * d - a * b)
  set z : ℂ := a + b - (a * b) * w
  have hw : w * (c * d - a * b) = (c + d) - (a + b) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hprod.symm)
  have hz₁ : z + (a * b) * w = a + b := by dsimp [z]; ring
  have hz₂ : z + (c * d) * w = c + d := by
    change (a + b - (a * b) * w) + (c * d) * w = c + d
    linear_combination hw
  have hconj := (solution_unique hprod hz₁ hz₂
    (conjugate_secant_equation hp hs hz₁) (conjugate_secant_equation hq ht hz₂)).2
  refine ⟨z, ⟨(mem_secant_iff hab ha hb).mpr ?_, (mem_secant_iff hcd hc hd).mpr ?_⟩, ?_⟩
  · simpa only [hconj] using hz₁
  · simpa only [hconj] using hz₂
  · intro y hy
    exact (solution_unique hprod hz₁ hz₂
      ((mem_secant_iff hab ha hb).mp hy.1) ((mem_secant_iff hcd hc hd).mp hy.2)).1

end A344899



namespace A344899

open scoped BigOperators

def vertexPairs (n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  (Finset.univ : Finset (ZMod n)).powersetCard 2

def pairSum {n : ℕ} (p : Finset (ZMod n)) : ZMod n :=
  ∑ x ∈ p, x

@[simp] theorem mem_vertexPairs {n : ℕ} [NeZero n] {p : Finset (ZMod n)} :
    p ∈ vertexPairs n ↔ p.card = 2 := by
  simp [vertexPairs, Finset.mem_powersetCard]

theorem card_vertexPairs {n : ℕ} [NeZero n] :
    (vertexPairs n).card = n.choose 2 := by
  simp [vertexPairs, Finset.card_powersetCard, ZMod.card]

theorem pair_at_endpoint {α : Type*} [DecidableEq α] {p : Finset α}
    (hp : p.card = 2) {x : α} (hx : x ∈ p) :
    ∃ y, x ≠ y ∧ p = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
  rcases Finset.mem_insert.mp hx with hxa | hxb
  · subst x
    exact ⟨b, hab, rfl⟩
  · have hxb' : x = b := Finset.mem_singleton.mp hxb
    subst x
    exact ⟨a, hab.symm, by ext z; simp [or_comm]⟩

theorem pairSum_pair {n : ℕ} {x y : ZMod n} (hxy : x ≠ y) :
    pairSum ({x, y} : Finset (ZMod n)) = x + y := by
  simp [pairSum, Finset.sum_insert, hxy]

theorem pair_eq_of_sum_eq_of_mem {n : ℕ} {p q : Finset (ZMod n)}
    (hp : p.card = 2) (hq : q.card = 2) (hs : pairSum p = pairSum q)
    {x : ZMod n} (hxp : x ∈ p) (hxq : x ∈ q) :
    p = q := by
  obtain ⟨y, hxy, rfl⟩ := pair_at_endpoint hp hxp
  obtain ⟨z, hxz, rfl⟩ := pair_at_endpoint hq hxq
  rw [pairSum_pair hxy, pairSum_pair hxz] at hs
  obtain rfl := add_left_cancel hs
  rfl

private theorem existsUnique_fixed_sum_reflection {n : ℕ} (hn : Odd n) (s : ZMod n) :
    ∃! x : ZMod n, x = s - x := by
  obtain ⟨k, hk⟩ := hn
  have hzero : (n : ZMod n) = 0 := ZMod.natCast_self n
  have hk' := congrArg (fun m : ℕ => (m : ZMod n)) hk
  push_cast at hk'
  have hinv : (2 : ZMod n) * ((k : ZMod n) + 1) = 1 := by
    linear_combination hzero - hk'
  let t : ZMod n := ((k : ZMod n) + 1) * s
  have ht : 2 * t = s := by
    change (2 : ZMod n) * (((k : ZMod n) + 1) * s) = s
    rw [← mul_assoc, hinv, one_mul]
  refine ⟨t, by linear_combination ht, ?_⟩
  intro x hx
  have hx' : 2 * x = s := by linear_combination hx
  calc
    x = ((k : ZMod n) + 1) * (2 * x) := by
      rw [← mul_assoc, mul_comm _ (2 : ZMod n), hinv, one_mul]
    _ = t := by rw [hx']

theorem card_vertexPairs_sum {n : ℕ} [NeZero n] (hn : Odd n) (s : ZMod n) :
    ((vertexPairs n).filter (fun p => pairSum p = s)).card = (n - 1) / 2 := by
  classical
  let P := (vertexPairs n).filter (fun p => pairSum p = s)
  let U := (Finset.univ : Finset (ZMod n)).filter (fun x => x ≠ s - x)
  let f (x : ZMod n) : Finset (ZMod n) := {x, s - x}
  obtain ⟨t, ht, htuniq⟩ := existsUnique_fixed_sum_reflection hn s
  have hU : U.card = n - 1 := by
    have hU' : U = Finset.univ.erase t := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact not_congr ⟨fun hx => htuniq x hx, fun h => h.symm ▸ ht⟩
    rw [hU', Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, ZMod.card]
  have hf : ∀ x ∈ U, f x ∈ P := by
    intro x hx
    have hx' : x ≠ s - x := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨mem_vertexPairs.mpr ?_, ?_⟩
    · exact Finset.card_eq_two.mpr ⟨x, s - x, hx', rfl⟩
    · rw [show f x = {x, s - x} from rfl, pairSum_pair hx']
      abel
  have hFiber (p : Finset (ZMod n)) (hp : p ∈ P) :
      (U.filter (fun x => f x = p)).card = 2 := by
    have hpCard : p.card = 2 := mem_vertexPairs.mp (Finset.mem_filter.mp hp).1
    have hpSum : pairSum p = s := (Finset.mem_filter.mp hp).2
    have heq : U.filter (fun x => f x = p) = p := by
      ext x
      constructor
      · intro hx
        rw [← (Finset.mem_filter.mp hx).2]
        simp [f]
      · intro hx
        obtain ⟨y, hxy, hp'⟩ := pair_at_endpoint hpCard hx
        have hs : x + y = s := by simpa only [hp', pairSum_pair hxy] using hpSum
        have hy : s - x = y := by rw [← hs]; abel
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hy] using hxy⟩,
          by rw [hp']; simp only [f, hy]⟩
    rw [heq, hpCard]
  have hfiltered : U.filter (fun x => f x ∈ P) = U := Finset.filter_eq_self.mpr hf
  have hsum := Finset.sum_card_fiberwise_eq_card_filter U P f
  have hsum' : ∑ p ∈ P, (U.filter (fun x => f x = p)).card = P.card * 2 := by
    rw [Finset.sum_congr rfl hFiber]
    simp
  rw [hsum', hfiltered, hU] at hsum
  change P.card = (n - 1) / 2
  omega

theorem card_vertexPairs_shared {n : ℕ} [NeZero n] {p : Finset (ZMod n)}
    (hp : p ∈ vertexPairs n) :
    ((vertexPairs n).filter (fun q => q ≠ p ∧ ¬ Disjoint p q)).card = 2 * (n - 2) := by
  classical
  let U := (Finset.univ : Finset (ZMod n)) \ p
  let V := (vertexPairs n).filter (fun q => q ≠ p ∧ ¬ Disjoint p q)
  have hpCard := mem_vertexPairs.mp hp
  have hU : U.card = n - 2 := by
    simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ p), ZMod.card, hpCard]
  have hmemU (x : ZMod n) : x ∈ U ↔ x ∉ p := by simp [U]
  have hcard : (p.product U).card = V.card := by
    refine Finset.card_bij (fun x _ => ({x.1, x.2} : Finset (ZMod n))) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
      have hy' := (hmemU y).mp hy
      have hxy : x ≠ y := fun e => hy' (e ▸ hx)
      refine Finset.mem_filter.mpr ⟨mem_vertexPairs.mpr (Finset.card_eq_two.mpr ⟨x, y, hxy, rfl⟩),
        ?_, ?_⟩
      · intro e
        exact hy' (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      · intro hd
        exact Finset.disjoint_left.mp hd hx (Finset.mem_insert_self x _)
    · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy heq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
      obtain ⟨hc, hd⟩ := Finset.mem_product.mp hy
      have ha' : a ∈ ({c, d} : Finset (ZMod n)) := by
        rw [← heq]
        exact Finset.mem_insert_self _ _
      have hb' : b ∈ ({c, d} : Finset (ZMod n)) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hac : a = c := (Finset.mem_insert.mp ha').resolve_right fun e =>
        (hmemU d).mp hd ((Finset.mem_singleton.mp e) ▸ ha)
      have hbd : b = d := Finset.mem_singleton.mp ((Finset.mem_insert.mp hb').resolve_left fun e =>
        (hmemU b).mp hb (e.symm ▸ hc))
      exact Prod.ext hac hbd
    · intro q hq
      obtain ⟨hqP, hqp, hDisj⟩ := Finset.mem_filter.mp hq
      obtain ⟨x, hxp, hxq⟩ := Finset.not_disjoint_iff.mp hDisj
      obtain ⟨y, hxy, hyq⟩ := pair_at_endpoint (mem_vertexPairs.mp hqP) hxq
      have hy : y ∉ p := by
        intro hyp
        have hsub : q ⊆ p := by
          rw [hyq]
          exact Finset.insert_subset_iff.mpr ⟨hxp, Finset.singleton_subset_iff.mpr hyp⟩
        exact hqp (Finset.eq_of_subset_of_card_le hsub (by rw [hpCard, mem_vertexPairs.mp hqP]))
      exact ⟨(x, y), Finset.mem_product.mpr ⟨hxp, (hmemU y).mpr hy⟩, hyq.symm⟩
  change V.card = _
  calc
    V.card = (p.product U).card := hcard.symm
    _ = p.card * U.card := Finset.card_product _ _
    _ = 2 * (n - 2) := by rw [hpCard, hU]

theorem card_vertexPairs_partition {n : ℕ} [NeZero n]
    (hn : Odd n) {p : Finset (ZMod n)} (hp : p ∈ vertexPairs n) :
    ((vertexPairs n).filter (fun q => pairSum q ≠ pairSum p ∧ Disjoint p q)).card +
      ((n - 1) / 2 + 2 * (n - 2)) = (vertexPairs n).card := by
  classical
  let A := (vertexPairs n).filter (fun q => pairSum q = pairSum p)
  let B := (vertexPairs n).filter (fun q => q ≠ p ∧ ¬ Disjoint p q)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q hqA hqB
    obtain ⟨hq, hqSum⟩ := Finset.mem_filter.mp hqA
    obtain ⟨_, hqp, hDisj⟩ := Finset.mem_filter.mp hqB
    obtain ⟨x, hxp, hxq⟩ := Finset.not_disjoint_iff.mp hDisj
    exact hqp (pair_eq_of_sum_eq_of_mem (mem_vertexPairs.mp hq) (mem_vertexPairs.mp hp) hqSum hxq hxp)
  have hsubset : A ∪ B ⊆ vertexPairs n :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have heq :
      (vertexPairs n).filter (fun q => pairSum q ≠ pairSum p ∧ Disjoint p q) =
        vertexPairs n \ (A ∪ B) := by
    ext q
    simp only [A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hq, hs, hd⟩
      exact ⟨hq, fun h => h.elim (fun hs' => hs hs'.2) (fun hd' => hd'.2.2 hd)⟩
    · rintro ⟨hq, hb⟩
      refine ⟨hq, fun hs => hb (Or.inl ⟨hq, hs⟩), ?_⟩
      by_contra hd
      by_cases hqp : q = p
      · exact hb (Or.inl ⟨hq, congrArg pairSum hqp⟩)
      · exact hb (Or.inr ⟨hq, hqp, hd⟩)
  have hA : A.card = (n - 1) / 2 := card_vertexPairs_sum hn (pairSum p)
  have hB : B.card = 2 * (n - 2) := card_vertexPairs_shared hp
  rw [heq, ← hA, ← hB, ← Finset.card_union_of_disjoint hAB]
  exact Finset.card_sdiff_add_card_eq_card hsubset

theorem card_vertexPairs_disjoint_different_sum {n : ℕ} [NeZero n]
    (hn : Odd n) {p : Finset (ZMod n)} (hp : p ∈ vertexPairs n) :
    ((vertexPairs n).filter (fun q => pairSum q ≠ pairSum p ∧ Disjoint p q)).card =
      (vertexPairs n).card - ((n - 1) / 2 + 2 * (n - 2)) := by
  have h := card_vertexPairs_partition hn hp
  omega

end A344899



namespace OMA.S_oeis_a344899

private def adjacentSegments (F : Set ℝ) : Set (Set ℝ) :=
  {S | ∃ x ∈ F, ∃ y ∈ F, x < y ∧ Set.Ioo x y ∩ F = ∅ ∧ S = Set.Icc x y}

private theorem adjacentSegments_index (F : Set ℝ) (hF : F.Finite) :
    ∃ g : Fin (F.ncard - 1) → Set ℝ,
      Function.Injective g ∧ Set.range g = adjacentSegments F := by
  classical
  let s := hF.toFinset
  have hs : s.card = F.ncard := (Set.ncard_eq_toFinset_card F hF).symm
  let e : Fin F.ncard ≃o ↥s := s.orderIsoOfFin hs
  let lo (i : Fin (F.ncard - 1)) : Fin F.ncard := ⟨i.val, by
    have := i.isLt
    omega⟩
  let hi (i : Fin (F.ncard - 1)) : Fin F.ncard := ⟨i.val + 1, by
    have := i.isLt
    omega⟩
  let g (i : Fin (F.ncard - 1)) : Set ℝ := Set.Icc (e (lo i) : ℝ) (e (hi i) : ℝ)
  have hlt (i : Fin (F.ncard - 1)) : (e (lo i) : ℝ) < (e (hi i) : ℝ) := by
    apply e.strictMono
    change i.val < i.val + 1
    omega
  refine ⟨g, ?_, ?_⟩
  · intro i j h
    have hi' : (e (lo i) : ℝ) ∈ g i := ⟨le_rfl, (hlt i).le⟩
    have hj' : (e (lo j) : ℝ) ∈ g j := ⟨le_rfl, (hlt j).le⟩
    rw [h] at hi'
    rw [← h] at hj'
    have hleft : (e (lo i) : ℝ) = (e (lo j) : ℝ) := le_antisymm hj'.1 hi'.1
    have hlo : lo i = lo j := e.injective (Subtype.ext hleft)
    exact Fin.ext (congrArg (fun k : Fin F.ncard => k.val) hlo)
  · ext S
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨_, hF.mem_toFinset.mp (e (lo i)).property,
        _, hF.mem_toFinset.mp (e (hi i)).property, hlt i, ?_, rfl⟩
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      let z' : ↥s := ⟨z, hF.mem_toFinset.mpr hz.2⟩
      have hlower := e.symm.strictMono (show e (lo i) < z' from hz.1.1)
      have hupper := e.symm.strictMono (show z' < e (hi i) from hz.1.2)
      simp only [OrderIso.symm_apply_apply] at hlower hupper
      change i.val < (e.symm z').val at hlower
      change (e.symm z').val < i.val + 1 at hupper
      omega
    · rintro ⟨x, hx, y, hy, hxy, hclear, rfl⟩
      let x' : ↥s := ⟨x, hF.mem_toFinset.mpr hx⟩
      let y' : ↥s := ⟨y, hF.mem_toFinset.mpr hy⟩
      let a := e.symm x'
      let b := e.symm y'
      have ha : e a = x' := e.apply_symm_apply _
      have hb : e b = y' := e.apply_symm_apply _
      have hab : a.val < b.val := e.symm.strictMono (show x' < y' from hxy)
      have hbcard := b.isLt
      have hadj : a.val + 1 = b.val := by
        by_contra h
        let j : Fin F.ncard := ⟨a.val + 1, by omega⟩
        have haj : a < j := by
          change a.val < a.val + 1
          omega
        have hjb : j < b := by
          change a.val + 1 < b.val
          omega
        have hxj := e.strictMono haj
        have hjy := e.strictMono hjb
        rw [ha] at hxj
        rw [hb] at hjy
        have hj : (e j : ℝ) ∈ Set.Ioo x y ∩ F :=
          ⟨⟨hxj, hjy⟩, hF.mem_toFinset.mp (e j).property⟩
        simp [hclear] at hj
      let i : Fin (F.ncard - 1) := ⟨a.val, by omega⟩
      have hlo : lo i = a := Fin.ext rfl
      have hhi : hi i = b := Fin.ext hadj
      refine ⟨i, ?_⟩
      change Set.Icc (e (lo i) : ℝ) (e (hi i) : ℝ) = Set.Icc x y
      rw [hlo, hhi, ha, hb]

private theorem adjacentSegments_ncard (F : Set ℝ) (hF : F.Finite) :
    (adjacentSegments F).ncard = F.ncard - 1 := by
  obtain ⟨g, hg, hF'⟩ := adjacentSegments_index F hF
  rw [← hF', Set.ncard_range_of_injective hg]
  simp

/-- Closed segments on `L` joining distinct nodes with no node in their interior. -/
def adjacentSegmentsOn (N L : Set ℂ) : Set (Set ℂ) :=
  {S | ∃ p ∈ N ∩ L, ∃ q ∈ N ∩ L, p ≠ q ∧
    (∀ z ∈ N, z ∉ openSegment ℝ p q) ∧ S = segment ℝ p q}

theorem adjacentSegmentsOn_finite (N L : Set ℂ) (hN : N.Finite) :
    (adjacentSegmentsOn N L).Finite := by
  refine ((hN.prod hN).image (fun p : ℂ × ℂ => segment ℝ p.1 p.2)).subset ?_
  rintro S ⟨p, hp, q, hq, _, _, rfl⟩
  exact ⟨(p, q), ⟨hp.1, hq.1⟩, rfl⟩

private theorem adjacentSegmentsOn_range_ncard
    (f : AffineMap ℝ ℝ ℂ) (hf : Function.Injective f) (N : Set ℂ) (hN : N.Finite) :
    (adjacentSegmentsOn N (Set.range f)).ncard = (N ∩ Set.range f).ncard - 1 := by
  let F : Set ℝ := f ⁻¹' N
  let g : Set ℝ → Set ℂ := Set.image f
  have hF : F.Finite := hN.preimage hf.injOn
  have hg : Function.Injective g := Set.image_injective.mpr hf
  have hNF : f '' F = N ∩ Set.range f := Set.image_preimage_eq_inter_range
  have hSeg {x y : ℝ} (hxy : x < y) : g (Set.Icc x y) = segment ℝ (f x) (f y) := by
    change f '' Set.Icc x y = _
    rw [← segment_eq_Icc hxy.le, image_segment]
  have hOpen {x y : ℝ} (hxy : x < y) :
      f '' Set.Ioo x y = openSegment ℝ (f x) (f y) := by
    rw [← openSegment_eq_Ioo hxy, image_openSegment]
  have hClear {x y : ℝ} (hxy : x < y) :
      Set.Ioo x y ∩ F = ∅ ↔ ∀ z ∈ N, z ∉ openSegment ℝ (f x) (f y) := by
    rw [← hOpen hxy]
    constructor
    · intro h z hz hz'
      obtain ⟨t, ht, rfl⟩ := hz'
      exact Set.eq_empty_iff_forall_notMem.mp h t ⟨ht, hz⟩
    · intro h
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, htF⟩
      exact h (f t) htF ⟨t, ht, rfl⟩
  have heq : g '' adjacentSegments F = adjacentSegmentsOn N (Set.range f) := by
    ext S
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, hxy, h, rfl⟩, rfl⟩
      exact ⟨f x, ⟨hx, Set.mem_range_self x⟩, f y, ⟨hy, Set.mem_range_self y⟩,
        fun hxy' => hxy.ne (hf hxy'), (hClear hxy).mp h, hSeg hxy⟩
    · rintro ⟨p, hp, q, hq, hpq, h, rfl⟩
      obtain ⟨x, rfl⟩ := hp.2
      obtain ⟨y, rfl⟩ := hq.2
      have hxy : x ≠ y := fun hxy' => hpq (congrArg (fun t => f t) hxy')
      rcases lt_or_gt_of_ne hxy with hxy | hyx
      · exact ⟨Set.Icc x y, ⟨x, hp.1, y, hq.1, hxy, (hClear hxy).mpr h, rfl⟩, hSeg hxy⟩
      · have h' : ∀ z ∈ N, z ∉ openSegment ℝ (f y) (f x) := by
          simpa only [openSegment_symm ℝ (f y) (f x)] using h
        exact ⟨Set.Icc y x, ⟨y, hq.1, x, hp.1, hyx, (hClear hyx).mpr h', rfl⟩,
          (hSeg hyx).trans (segment_symm ℝ (f y) (f x))⟩
  rw [← heq, Set.ncard_image_of_injective _ hg, adjacentSegments_ncard F hF,
    ← hNF, Set.ncard_image_of_injective _ hf]

theorem adjacentSegmentsOn_ncard (N : Set ℂ) (hN : N.Finite) {p q : ℂ} (hpq : p ≠ q) :
    (adjacentSegmentsOn N (affineSpan ℝ ({p, q} : Set ℂ))).ncard =
      (N ∩ (affineSpan ℝ ({p, q} : Set ℂ) : Set ℂ)).ncard - 1 := by
  let f : AffineMap ℝ ℝ ℂ := AffineMap.lineMap p q
  have hf : Function.Injective f := AffineMap.lineMap_injective ℝ hpq
  have hRange : Set.range f = (affineSpan ℝ ({p, q} : Set ℂ) : Set ℂ) := by
    ext z
    exact (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).symm
  rw [← hRange]
  exact adjacentSegmentsOn_range_ncard f hf N hN


end OMA.S_oeis_a344899



namespace A344899

open Set Complex
open scoped ComplexConjugate
open OMA.S_oeis_a344899 (vertex lines nodes edges a)

noncomputable def rootVertex {n : ℕ} (i : ZMod n) : ℂ := omega n ^ i.val

theorem rootVertex_unit {n : ℕ} (i : ZMod n) :
    rootVertex i * conj (rootVertex i) = 1 := power_omega_unit n i.val

theorem rootVertex_injective {n : ℕ} [NeZero n] :
    Function.Injective (@rootVertex n) := by
  intro i j h
  have hmod := (power_eq_iff_mod (Nat.pos_of_ne_zero (NeZero.ne n)) i.val j.val).mp h
  rw [Nat.mod_eq_of_lt i.val_lt, Nat.mod_eq_of_lt j.val_lt] at hmod
  exact (ZMod.natCast_zmod_val i).symm.trans <|
    (congrArg (fun k : ℕ => (k : ZMod n)) hmod).trans (ZMod.natCast_zmod_val j)

theorem rootVertex_add {n : ℕ} [NeZero n] (i j : ZMod n) :
    rootVertex (i + j) = rootVertex i * rootVertex j := by
  unfold rootVertex
  rw [← pow_add, ZMod.val_add]
  apply (power_eq_iff_mod (Nat.pos_of_ne_zero (NeZero.ne n)) _ _).mpr
  simp

theorem vertex_eq_rootVertex {n : ℕ} (i : Fin n) :
    vertex n i = rootVertex ((i.val : ℕ) : ZMod n) := by
  rw [vertex, rootVertex, ZMod.val_natCast_of_lt i.isLt, vertex_power]

theorem rootVertex_range {n : ℕ} [NeZero n] :
    Set.range (@rootVertex n) = Set.range (vertex n) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i.val, i.val_lt⟩, ?_⟩
    rw [vertex_eq_rootVertex]
    exact congrArg rootVertex (ZMod.natCast_zmod_val i)
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, (vertex_eq_rootVertex i).symm⟩

abbrev Chord (n : ℕ) [NeZero n] := ↥(vertexPairs n)

section

variable {n : ℕ} [NeZero n]

noncomputable def chordLine (p : Chord n) : AffineSubspace ℝ ℂ :=
  affineSpan ℝ (rootVertex '' (p.val : Set (ZMod n)))

noncomputable def chordProduct (p : Chord n) : ℂ := rootVertex (pairSum p.val)

noncomputable def chordSum (p : Chord n) : ℂ := ∑ i ∈ p.val, rootVertex i

theorem chord_rep (p : Chord n) : ∃ i j : ZMod n, i ≠ j ∧ p.val = {i, j} :=
  Finset.card_eq_two.mp (Finset.mem_powersetCard.mp p.property).2

theorem chordLine_eq {p : Chord n} {i j : ZMod n} (h : p.val = {i,j}) :
    chordLine p = affineSpan ℝ {rootVertex i, rootVertex j} := by
  simp [chordLine, h, Set.image_insert_eq]

theorem chordProduct_eq {p : Chord n} {i j : ZMod n} (hij : i ≠ j)
    (h : p.val = {i,j}) :
    chordProduct p = rootVertex i * rootVertex j := by
  simp [chordProduct, pairSum, h, Finset.sum_pair hij, rootVertex_add]

theorem chordSum_eq {p : Chord n} {i j : ZMod n} (hij : i ≠ j)
    (h : p.val = {i,j}) :
    chordSum p = rootVertex i + rootVertex j := by
  simp [chordSum, h, Finset.sum_pair hij]

theorem mem_chordLine_iff (p : Chord n) (z : ℂ) :
    z ∈ chordLine p ↔ z + chordProduct p * conj z = chordSum p := by
  obtain ⟨i,j,hij,hp⟩ := chord_rep p
  rw [chordLine_eq hp, chordProduct_eq hij hp, chordSum_eq hij hp]
  exact mem_secant_iff (rootVertex_injective.ne hij) (rootVertex_unit i) (rootVertex_unit j)

theorem rootVertex_mem_chordLine (p : Chord n) (i : ZMod n) :
    rootVertex i ∈ chordLine p ↔ i ∈ p.val := by
  constructor
  · intro h
    obtain ⟨j,k,hjk,hp⟩ := chord_rep p
    rw [chordLine_eq hp] at h
    have hjk' := rootVertex_injective.ne hjk
    have hends := eq_endpoint_of_mem_secant hjk' (rootVertex_unit j) (rootVertex_unit k)
      (rootVertex_unit i) h
    rcases hends with hj | hk
    · simp [hp, rootVertex_injective hj]
    · simp [hp, rootVertex_injective hk]
  · intro h
    exact subset_affineSpan ℝ _ ⟨i, h, rfl⟩

theorem chordLine_injective : Function.Injective (@chordLine n _) := by
  intro p q hpq
  apply Subtype.ext
  ext i
  rw [← rootVertex_mem_chordLine p, ← rootVertex_mem_chordLine q, hpq]

theorem chordLine_range : Set.range (@chordLine n _) = lines n := by
  ext L
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨i,j,hij,hp⟩ := chord_rep p
    refine ⟨⟨i.val, i.val_lt⟩, ⟨j.val, j.val_lt⟩, ?_, ?_⟩
    · intro he
      apply hij
      simpa only [ZMod.natCast_zmod_val] using
        congrArg (fun k : Fin n => (k.val : ZMod n)) he
    · rw [chordLine_eq hp, vertex_eq_rootVertex, vertex_eq_rootVertex]
      simp only [ZMod.natCast_zmod_val]
  · rintro ⟨i,j,hij,rfl⟩
    have hi : (i.val : ZMod n) ≠ j.val := by
      intro he
      apply hij
      apply Fin.ext
      simpa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using
        congrArg ZMod.val he
    let p : Chord n := ⟨{(i.val : ZMod n), (j.val : ZMod n)}, by
      simp [vertexPairs, Finset.card_pair hi]⟩
    refine ⟨p, ?_⟩
    rw [chordLine_eq (p := p) rfl, vertex_eq_rootVertex, vertex_eq_rootVertex]

end

theorem zero_case : (a 1 : ℚ) = 0 := by
  have hz : edges 1 = ∅ := by
    ext e
    constructor
    · rintro ⟨x,hx,y,hy,hne,⟨L,hL,hxL,hyL⟩,hopen,he⟩
      obtain ⟨i,j,hij,hline⟩ := hL
      exact (hij (Subsingleton.elim _ _)).elim
    · simp
  simp [a, hz]

end A344899



namespace A344899

open Set
open scoped ComplexConjugate
open OMA.S_oeis_a344899 (vertex lines nodes)

section

variable {n : ℕ} [NeZero n]

theorem chordProduct_ne_of_common {p q : Chord n} (hpq : p ≠ q) {z : ℂ}
    (hp : z ∈ chordLine p) (hq : z ∈ chordLine q) : chordProduct p ≠ chordProduct q := by
  intro he
  have hs := (mem_chordLine_iff p z).mp hp
  rw [he, (mem_chordLine_iff q z).mp hq] at hs
  apply hpq
  apply chordLine_injective
  ext x
  simp only [mem_chordLine_iff, he, hs]

theorem chords_intersect {p q : Chord n} (hpq : chordProduct p ≠ chordProduct q) :
    ∃! z : ℂ, z ∈ chordLine p ∧ z ∈ chordLine q := by
  obtain ⟨i,j,hij,hp⟩ := chord_rep p
  obtain ⟨k,l,hkl,hq⟩ := chord_rep q
  rw [chordLine_eq hp, chordLine_eq hq]
  rw [chordProduct_eq hij hp, chordProduct_eq hkl hq] at hpq
  exact existsUnique_secant_intersection
    (rootVertex_injective.ne hij) (rootVertex_injective.ne hkl)
    (rootVertex_unit i) (rootVertex_unit j) (rootVertex_unit k) (rootVertex_unit l) hpq

theorem three_chords_vertex (ho : Odd n) {p q r : Chord n} {z : ℂ}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (hp : z ∈ chordLine p) (hq : z ∈ chordLine q) (hr : z ∈ chordLine r) :
    z ∈ Set.range (vertex n) := by
  have hpq' := chordProduct_ne_of_common hpq hp hq
  have hqr' := chordProduct_ne_of_common hqr hq hr
  have hrp' := chordProduct_ne_of_common hrp hr hp
  obtain ⟨i,j,hij,hp'⟩ := chord_rep p
  obtain ⟨k,l,hkl,hq'⟩ := chord_rep q
  obtain ⟨m,o,hmo,hr'⟩ := chord_rep r
  have h₁ := (mem_chordLine_iff p z).mp hp
  have h₂ := (mem_chordLine_iff q z).mp hq
  have h₃ := (mem_chordLine_iff r z).mp hr
  rw [chordProduct_eq hij hp', chordSum_eq hij hp'] at h₁
  rw [chordProduct_eq hkl hq', chordSum_eq hkl hq'] at h₂
  rw [chordProduct_eq hmo hr', chordSum_eq hmo hr'] at h₃
  rw [chordProduct_eq hij hp', chordProduct_eq hkl hq'] at hpq'
  rw [chordProduct_eq hkl hq', chordProduct_eq hmo hr'] at hqr'
  rw [chordProduct_eq hmo hr', chordProduct_eq hij hp'] at hrp'
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hu : z * conj z = 1 :=
    concurrence_of_odd_roots hn ho (primitive_omega hn)
      i.val j.val k.val l.val m.val o.val
      (by simpa only [rootVertex, mul_comm (conj z)] using h₁.symm)
      (by simpa only [rootVertex, mul_comm (conj z)] using h₂.symm)
      (by simpa only [rootVertex, mul_comm (conj z)] using h₃.symm) hpq' hqr' hrp'
  rw [chordLine_eq hp'] at hp
  rw [← rootVertex_range]
  rcases eq_endpoint_of_mem_secant (rootVertex_injective.ne hij)
    (rootVertex_unit i) (rootVertex_unit j) hu hp with hi | hj
  · exact ⟨i, hi.symm⟩
  · exact ⟨j, hj.symm⟩

abbrev GoodChord (p : Chord n) :=
  {q : Chord n // pairSum q.val ≠ pairSum p.val ∧ Disjoint p.val q.val}

theorem goodChord_product_ne {p : Chord n} (q : GoodChord p) :
    chordProduct p ≠ chordProduct q.val :=
  rootVertex_injective.ne q.property.1.symm

noncomputable def intersectionPoint {p : Chord n} (q : GoodChord p) : ℂ :=
  (chords_intersect (goodChord_product_ne q)).exists.choose

theorem intersectionPoint_mem {p : Chord n} (q : GoodChord p) :
    intersectionPoint q ∈ chordLine p ∧ intersectionPoint q ∈ chordLine q.val :=
  (chords_intersect (goodChord_product_ne q)).exists.choose_spec

theorem intersectionPoint_nonvertex {p : Chord n} (q : GoodChord p) :
    intersectionPoint q ∉ Set.range (vertex n) := by
  rw [← rootVertex_range]
  rintro ⟨i,he⟩
  have hi := intersectionPoint_mem q
  rw [← he, rootVertex_mem_chordLine, rootVertex_mem_chordLine] at hi
  exact (Finset.disjoint_left.mp q.property.2 hi.1 hi.2)

theorem intersectionPoint_injective (ho : Odd n) (p : Chord n) :
    Function.Injective (@intersectionPoint n _ p) := by
  intro q r he
  by_contra hqr
  have hpq : p ≠ q.val := fun h => goodChord_product_ne q (congrArg chordProduct h)
  have hrp : r.val ≠ p := fun h => goodChord_product_ne r (congrArg chordProduct h.symm)
  have hq := intersectionPoint_mem q
  have hr := intersectionPoint_mem r
  rw [← he] at hr
  exact intersectionPoint_nonvertex q <|
    three_chords_vertex ho hpq (fun h => hqr (Subtype.ext h)) hrp hq.1 hq.2 hr.2

theorem nodes_on_chord (p : Chord n) :
    nodes n ∩ (chordLine p : Set ℂ) =
      rootVertex '' (p.val : Set (ZMod n)) ∪ Set.range (@intersectionPoint n _ p) := by
  ext z
  constructor
  · rintro ⟨hz,hp⟩
    rcases hz with hz | hz
    · left
      rw [← rootVertex_range] at hz
      obtain ⟨i,rfl⟩ := hz
      exact ⟨i, (rootVertex_mem_chordLine p i).mp hp, rfl⟩
    · by_cases hvertex : z ∈ Set.range (vertex n)
      · rw [← rootVertex_range] at hvertex
        obtain ⟨i,hi⟩ := hvertex
        left
        exact ⟨i, (rootVertex_mem_chordLine p i).mp (hi.symm ▸ hp), hi⟩
      right
      obtain ⟨L₁,hL₁,L₂,hL₂,hne,hz₁,hz₂⟩ := hz
      have line_mem (L : AffineSubspace ℝ ℂ) (hL : L ∈ lines n) :
          ∃ q : Chord n, chordLine q = L := by
        rw [← chordLine_range] at hL
        exact hL
      obtain ⟨q₁,rfl⟩ := line_mem L₁ hL₁
      obtain ⟨q₂,rfl⟩ := line_mem L₂ hL₂
      have hq : ∃ q : Chord n, p ≠ q ∧ z ∈ chordLine q := by
        by_cases he : p = q₁
        · exact ⟨q₂, fun he' => hne (congrArg chordLine (he.symm.trans he')), hz₂⟩
        · exact ⟨q₁, he, hz₁⟩
      obtain ⟨q,hpq,hq⟩ := hq
      have hprod := chordProduct_ne_of_common hpq hp hq
      have hsum : pairSum q.val ≠ pairSum p.val :=
        fun he => hprod (congrArg rootVertex he.symm)
      have hdisj : Disjoint p.val q.val := by
        rw [Finset.disjoint_left]
        intro i hip hiq
        have hz' : rootVertex i ∈ chordLine p ∧ rootVertex i ∈ chordLine q :=
          ⟨(rootVertex_mem_chordLine p i).mpr hip, (rootVertex_mem_chordLine q i).mpr hiq⟩
        have he := (chords_intersect hprod).unique hz' ⟨hp,hq⟩
        apply hvertex
        rw [← rootVertex_range]
        exact ⟨i, he⟩
      let g : GoodChord p := ⟨q, hsum, hdisj⟩
      exact ⟨g, (chords_intersect hprod).unique (intersectionPoint_mem g) ⟨hp,hq⟩⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨q,rfl⟩)
    · refine ⟨Or.inl ?_, (rootVertex_mem_chordLine p i).mpr hi⟩
      rw [← rootVertex_range]
      exact ⟨i, rfl⟩
    · have h := intersectionPoint_mem q
      have hne : chordLine p ≠ chordLine q.val :=
        fun he => goodChord_product_ne q (congrArg chordProduct (chordLine_injective he))
      have hl (r : Chord n) : chordLine r ∈ lines n := by
        rw [← chordLine_range]
        exact ⟨r,rfl⟩
      exact ⟨Or.inr ⟨_,hl p,_,hl q.val,hne,h.1,h.2⟩, h.1⟩

theorem finite_nodes_on_chord (p : Chord n) : (nodes n ∩ (chordLine p : Set ℂ)).Finite := by
  rw [nodes_on_chord]
  exact (p.val.finite_toSet.image _).union (Set.finite_range _)

theorem ncard_nodes_on_chord (ho : Odd n) (p : Chord n) :
    (nodes n ∩ (chordLine p : Set ℂ)).ncard =
      2 + Nat.card (GoodChord p) := by
  rw [nodes_on_chord]
  have hdisj : Disjoint (rootVertex '' (p.val : Set (ZMod n)))
      (Set.range (@intersectionPoint n _ p)) := by
    rw [Set.disjoint_left]
    rintro z ⟨i,hi,rfl⟩ ⟨q,hq⟩
    apply intersectionPoint_nonvertex q
    rw [← rootVertex_range]
    exact ⟨i,hq.symm⟩
  rw [Set.ncard_union_eq hdisj (p.val.finite_toSet.image _) (Set.finite_range _),
    Set.ncard_image_of_injective _ rootVertex_injective, Set.ncard_coe_finset,
    Set.ncard_range_of_injective (intersectionPoint_injective ho p)]
  rw [(Finset.mem_powersetCard.mp p.property).2]

end

end A344899



namespace A344899

open Set
open OMA.S_oeis_a344899 (vertex lines nodes edges a adjacentSegmentsOn
  adjacentSegmentsOn_finite adjacentSegmentsOn_ncard)

section

variable {n : ℕ} [NeZero n]

theorem finite_polygon_nodes : (nodes n).Finite := by
  refine ((Set.finite_range (vertex n)).union
    (Set.finite_iUnion (fun p : Chord n => finite_nodes_on_chord p))).subset ?_
  intro z hz
  rcases hz with hv | ⟨L,hL,M,hM,hn,hzL,hzM⟩
  · exact Or.inl hv
  · have he : z ∈ nodes n := Or.inr ⟨L,hL,M,hM,hn,hzL,hzM⟩
    rw [← chordLine_range] at hL
    obtain ⟨p,rfl⟩ := hL
    exact Or.inr <| Set.mem_iUnion.mpr ⟨p, he, hzL⟩

private noncomputable def chordEdges (p : Chord n) :=
  adjacentSegmentsOn (nodes n) (chordLine p : Set ℂ)

private theorem chordEdges_mem {p : Chord n} {e : Set ℂ} (he : e ∈ chordEdges p) :
    e ∈ edges n := by
  obtain ⟨x,hx,y,hy,hne,hopen,heq⟩ := he
  have hl : chordLine p ∈ lines n := by
    rw [← chordLine_range]
    exact ⟨p,rfl⟩
  exact ⟨x,hx.1,y,hy.1,hne,⟨_,hl,hx.2,hy.2⟩,hopen,heq⟩

private theorem chordEdges_line_unique {p q : Chord n} {e : Set ℂ}
    (hp : e ∈ chordEdges p) (hq : e ∈ chordEdges q) : p = q := by
  obtain ⟨x,hx,y,hy,hne,hopen,rfl⟩ := hp
  obtain ⟨u,hu,v,hv,huv,hopen',he⟩ := hq
  have hs : segment ℝ x y ⊆ (chordLine q : Set ℂ) := by
    rw [he]
    exact (chordLine q).convex.segment_subset hu.2 hv.2
  by_contra hpq
  have hqx := hs (left_mem_segment ℝ x y)
  have hqy := hs (right_mem_segment ℝ x y)
  have hprod := chordProduct_ne_of_common hpq hx.2 hqx
  exact hne ((chords_intersect hprod).unique ⟨hx.2,hqx⟩ ⟨hy.2,hqy⟩)

private noncomputable def edgeEquiv : (Σ p : Chord n, chordEdges p) ≃ edges n := by
  classical
  let f : (Σ p : Chord n, chordEdges p) → edges n := fun e =>
    ⟨e.2.val, chordEdges_mem e.2.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p,⟨e,he⟩⟩ ⟨q,⟨e',he'⟩⟩ h
    have heq : e = e' := congrArg Subtype.val h
    subst e'
    have hpq := chordEdges_line_unique he he'
    subst q
    rfl
  · rintro ⟨e,he⟩
    obtain ⟨x,hx,y,hy,hne,⟨L,hl,hxL,hyL⟩,hopen,heq⟩ := he
    rw [← chordLine_range] at hl
    obtain ⟨p,rfl⟩ := hl
    exact ⟨⟨p,⟨e,x,⟨hx,hxL⟩,y,⟨hy,hyL⟩,hne,hopen,heq⟩⟩, rfl⟩

private theorem card_good_chords (ho : Odd n) (p : Chord n) :
    Nat.card (GoodChord p) + ((n-1)/2 + 2*(n-2)) = (vertexPairs n).card := by
  classical
  let e : GoodChord p ≃ ↥((vertexPairs n).filter (fun q =>
      pairSum q ≠ pairSum p.val ∧ Disjoint p.val q)) :=
    { toFun := fun q => ⟨q.val.val, Finset.mem_filter.mpr ⟨q.val.property,q.property⟩⟩
      invFun := fun q => ⟨⟨q.val,(Finset.mem_filter.mp q.property).1⟩,
        (Finset.mem_filter.mp q.property).2⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun q => by cases q; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_vertexPairs_partition ho p.property

private theorem edge_card_on_chord (ho : Odd n) (p : Chord n) :
    (chordEdges p).ncard = Nat.card (GoodChord p) + 1 := by
  have hn := ncard_nodes_on_chord ho p
  obtain ⟨i,j,hij,hp⟩ := chord_rep p
  unfold chordEdges
  rw [chordLine_eq hp]
  rw [adjacentSegmentsOn_ncard _ finite_polygon_nodes (rootVertex_injective.ne hij)]
  rw [chordLine_eq hp] at hn
  omega

theorem a_card (ho : Odd n) :
    a n = (vertexPairs n).card * ((vertexPairs n).card - ((n-1)/2 + 2*(n-2)) + 1) := by
  classical
  let (p : Chord n) : Finite (chordEdges p) :=
    (adjacentSegmentsOn_finite _ _ finite_polygon_nodes).to_subtype
  change Nat.card (edges n) = _
  rw [← Nat.card_congr (edgeEquiv (n := n)), Nat.card_sigma]
  change (∑ p : Chord n, (chordEdges p).ncard) = _
  have hc (p : Chord n) : Nat.card (GoodChord p) =
      (vertexPairs n).card - ((n-1)/2 + 2*(n-2)) :=
    Nat.eq_sub_of_add_eq (card_good_chords ho p)
  simp_rw [edge_card_on_chord ho, hc]
  simp [Chord]

end

theorem polygon_edge_formula : type_of% @OMA.S_oeis_a344899.main := by
  intro n ho
  by_cases h1 : n = 1
  · subst n
    rw [zero_case]
    norm_num
  have hn : 0 < n := ho.pos
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t,ht⟩ := ho
  have htpos : 0 < t := by omega
  have hhalf : (n-1)/2 = t := by omega
  have hcard : (vertexPairs n).card = n*t := by
    rw [card_vertexPairs, Nat.choose_two_right, show n-1 = t*2 by omega, ← mul_assoc]
    exact Nat.mul_div_cancel _ (by decide)
  have hp : (vertexPairs n).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Nat.mul_pos hn htpos
  obtain ⟨p,hp⟩ := hp
  have hbound : (n-1)/2 + 2*(n-2) ≤ (vertexPairs n).card := by
    have hc := card_good_chords ⟨t,ht⟩ (⟨p,hp⟩ : Chord n)
    omega
  have hn2 : 2 ≤ n := by omega
  rw [a_card ⟨t,ht⟩]
  push_cast [Nat.cast_sub hbound, Nat.cast_sub hn2]
  rw [hhalf, hcard]
  push_cast [Nat.cast_sub hn2]
  have hnQ : (n : ℚ) = 2*(t : ℚ)+1 := by exact_mod_cast (show n = 2*t+1 by omega)
  rw [hnQ]
  ring

end A344899


theorem OMA.solution : type_of% @OMA.S_oeis_a344899.main :=
  A344899.polygon_edge_formula
