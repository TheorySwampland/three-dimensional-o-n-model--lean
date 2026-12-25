module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Cross
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! The triangular square inequality of center/triangular.md, (1), moderate.md, section 四.
If at every point one of any two functions does not read the coordinate of the other, the
mean of the square of the sum of the readings is at least the sum of the means of `cost`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

variable {I C : Type} [Fintype I] {D : Data I C}

omit [Fintype I] in
theorem Data.Null.congr {f g : Table I C → ℝ} (hf : D.Null f) (h : ∀ z, f z = g z) :
    D.Null g := (funext h : f = g) ▸ hf

variable [DecidableEq I] [DecidableEq C]

namespace Data.Valid

section Null

variable {f g : Table I C → ℝ}

theorem null_add (hD : D.Valid) (hf : D.Null f) (hg : D.Null g) :
    D.Null fun z => f z + g z :=
  ⟨hf.tame.add hg.tame, by
    rw [integral_add (hf.tame.integrable hD) (hg.tame.integrable hD), hf.zero, hg.zero,
      add_zero]⟩

theorem null_sub (hD : D.Valid) (hf : D.Null f) (hg : D.Null g) :
    D.Null fun z => f z - g z :=
  ⟨hf.tame.sub hg.tame, by
    rw [integral_sub (hf.tame.integrable hD) (hg.tame.integrable hD), hf.zero, hg.zero,
      sub_zero]⟩

theorem null_sum (hD : D.Valid) {ι : Type*} (s : Finset ι) {f : ι → Table I C → ℝ}
    (hf : ∀ i ∈ s, D.Null (f i)) : D.Null fun z => ∑ i ∈ s, f i z :=
  ⟨.sum s fun i hi => (hf i hi).tame, by
    rw [integral_finsetSum _ fun i hi => (hf i hi).tame.integrable hD]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).zero⟩

end Null

variable {κ l : I × C} {φ φ' w w' w'' a a' b b' : Table I C → ℝ}

/-- The integration by parts of the magnetization, as a mean zero. -/
theorem null_flux (hD : D.Valid) (hφ : Smooth κ φ φ') (hw : Smooth κ w w') :
    D.Null fun z => φ z * D.flux κ w w' z - D.mag κ.1 z * w z * φ' z := by
  have h := hφ.mul hw
  have h1 := h.tame
  have h2 := h.tame'
  have := hD.tame_source κ
  refine Null.congr (f := fun z => -1 * (D.mag κ.1 z * (φ' z * w z + φ z * w' z) +
    φ z * w z * D.source κ z)) ⟨by tame_table, ?_⟩ fun z => ?_
  · rw [integral_const_mul, hD.parts κ _ _ h, mul_zero]
  · simp only [Data.flux]
    ring

/-- The integration by parts of the two-point functions, as a mean zero. -/
theorem null_fluxTwo (hD : D.Valid) (x : I) (hφ : Smooth κ φ φ') (hw : Smooth κ w w') :
    D.Null fun z => φ z * D.fluxTwo x κ w w' z - D.two x κ.1 z * w z * φ' z := by
  have h := hφ.mul hw
  have h1 := h.tame
  have h2 := h.tame'
  have := hD.tame_sourceTwo x κ
  refine Null.congr (f := fun z => -1 * (D.two x κ.1 z * (φ' z * w z + φ z * w' z) +
    φ z * w z * D.sourceTwo x κ z)) ⟨by tame_table, ?_⟩ fun z => ?_
  · rw [integral_const_mul, hD.partsTwo x κ _ _ h, mul_zero]
  · simp only [Data.fluxTwo]
    ring

/-- Two different coordinates, if the first function does not read the second. -/
theorem null_cross (hD : D.Valid) (h : κ ≠ l) (ha : Tame a) (ha' : Tame a')
    (hr : ∀ z t, a (Function.update z l t) = a z)
    (hr' : ∀ z t, a' (Function.update z l t) = a' z) (hb : Smooth l b b') :
    D.Null fun z => D.cross κ l a a' b b' z + D.mix κ l a b z := by
  have hq : Smooth l (D.pull κ a) fun _ => 0 :=
    .still (by unfold Data.pull; tame_table) fun z t => by simp [Data.pull, hr, h]
  have hg (x : I) : Smooth l (D.gain κ a a' x) fun z =>
      if x = κ.1 then (if κ.2 = l.2 then D.link κ.1 l.1 * a z else 0) else 0 := by
    refine ((Smooth.ite (x = κ.1) ((Smooth.still ha' hr').add
      (.still_mul ha hr (D.smooth_drift κ l))) (.const 0)).sub
      (.still (f := fun z => D.link κ.1 x * z κ * a z) (by tame_table)
        fun z t => by simp [hr, h])).congr fun z => ?_
    simp [h, mul_comm]
  refine (hD.null_sub (hD.null_flux hq hb)
    (hD.null_sum Finset.univ fun x _ => hD.null_fluxTwo x (hg x) hb)).congr fun z => ?_
  simp only [Data.cross, Data.mix, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_zero]
  split_ifs <;> ring

/-- Two different coordinates, if at every point one of the two functions does not read the
other coordinate. -/
theorem null_apart (hD : D.Valid) (h : κ ≠ l) (ha : Smooth κ a a') (hb : Smooth l b b')
    {O : Set (Table I C)} (hO : MeasurableSet O)
    (hκ : ∀ z t, Function.update z κ t ∈ O ↔ z ∈ O)
    (hl : ∀ z t, Function.update z l t ∈ O ↔ z ∈ O)
    (hin : ∀ z ∈ O, ∀ t, a (Function.update z l t) = a z ∧ a' (Function.update z l t) = a' z)
    (hout : ∀ z, z ∉ O → ∀ t,
      b (Function.update z κ t) = b z ∧ b' (Function.update z κ t) = b' z) :
    D.Null fun z => D.cross κ l a a' b b' z + D.mix κ l a b z := by
  classical
  let e : Table I C → ℝ := fun z => if z ∈ O then 1 else 0
  let c : Table I C → ℝ := fun z => if z ∈ O then 0 else 1
  have he : Tame e := ⟨.ite hO measurable_const measurable_const, 1, fun z _ => by
    by_cases hz : z ∈ O <;> simp [e, hz]⟩
  have hc : Tame c := ⟨.ite hO measurable_const measurable_const, 1, fun z _ => by
    by_cases hz : z ∈ O <;> simp [c, hz]⟩
  have h1 := hD.null_cross h (he.mul ha.tame) (he.mul ha.tame')
    (fun z t => by by_cases hz : z ∈ O <;> simp [e, hl, hz, hin])
    (fun z t => by by_cases hz : z ∈ O <;> simp [e, hl, hz, hin]) hb
  have h2 := hD.null_cross h.symm (hc.mul hb.tame) (hc.mul hb.tame')
    (fun z t => by by_cases hz : z ∈ O <;> simp [c, hκ, hz, hout])
    (fun z t => by by_cases hz : z ∈ O <;> simp [c, hκ, hz, hout]) ha
  refine (hD.null_add h1 h2).congr fun z => ?_
  rw [D.cross_mul, D.cross_mul, D.mix_mul, D.mix_mul, hD.cross_comm l κ, hD.mix_comm l κ]
  by_cases hz : z ∈ O <;> simp [e, c, hz]

/-- One coordinate. -/
theorem null_self (hD : D.Valid) (hw : Smooth κ w w') (hw' : Smooth κ w' w'') :
    D.Null fun z => D.cross κ κ w w' w w' z - (D.cost κ w w' z +
      2 * D.ease κ.1 * D.two κ.1 κ.1 z * w z ^ 2 +
      ∑ x, D.link κ.1 x * D.two κ.1 x z * w z ^ 2) := by
  have hq := ((Smooth.coordinate κ).mul hw).const_mul (D.field κ.1)
  have hg (x : I) := (Smooth.ite (x = κ.1) (hw'.add (hw.mul (D.smooth_drift κ κ)))
    (.const 0)).sub (((Smooth.coordinate κ).mul hw).const_mul (D.link κ.1 x))
  refine (hD.null_add (hD.null_sub (hD.null_flux hq hw)
    (hD.null_sum Finset.univ fun x _ => hD.null_fluxTwo x (hg x) hw))
    (hD.null_fluxTwo κ.1 hw' hw)).congr fun z => ?_
  have h1 : ∑ x, D.two x κ.1 z * w z * (D.link κ.1 x * (1 * w z + z κ * w' z)) =
      w z * (w z + z κ * w' z) * ∑ x, D.link κ.1 x * D.two κ.1 x z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hD.two_comm x]
    ring
  have h2 : ∑ x, D.gain κ w w' x z * D.fluxTwo x κ w w' z =
      ∑ x, ((if x = κ.1 then w' z + w z * D.drift κ z else 0) -
        D.link κ.1 x * (z κ * w z)) * D.fluxTwo x κ w w' z :=
    Finset.sum_congr rfl fun x _ => by simp only [Data.gain, mul_assoc]
  simp only [Data.cross, h2, Finset.sum_sub_distrib, mul_sub, h1, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hD.link_self, ← Finset.sum_mul]
  simp only [Data.pull, Data.fluxTwo, Data.sourceTwo, Data.cost]
  ring

end Data.Valid

/-- A symmetric form with nonnegative entries is at most its diagonal bound. -/
theorem sum_mul_le {K : Type*} [Fintype K] {A : K → K → ℝ} (h : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (u : K → ℝ) :
    ∑ i, ∑ j, A i j * (u i * u j) ≤ ∑ i, ∑ j, A i j * u i ^ 2 := by
  have h1 : ∑ i, ∑ j, A i j * u j ^ 2 = ∑ i, ∑ j, A i j * u i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have h2 : ∑ i, ∑ j, 2 * (A i j * (u i * u j)) ≤
      ∑ i, ∑ j, (A i j * u i ^ 2 + A i j * u j ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [mul_nonneg (h i j) (sq_nonneg (u i - u j))]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, h1] at h2
  linarith

/-- The mixed terms are bounded by the bond terms of the diagonal. -/
theorem Data.Valid.sum_mix_le [Fintype C] (hD : D.Valid) (w : I × C → Table I C → ℝ)
    (z : Table I C) :
    ∑ κ, ∑ l, D.mix κ l (w κ) (w l) z ≤
      ∑ κ : I × C, ∑ x, D.link κ.1 x * D.two κ.1 x z * w κ z ^ 2 := by
  have h (k : C) := sum_mul_le (A := fun i j => D.link i j * D.two i j z)
    (fun i j => mul_nonneg (hD.link_nonneg i j) (hD.two_nonneg i j z))
    (fun i j => by rw [hD.link_comm, hD.two_comm]) fun i => w (i, k) z
  simp only [Fintype.sum_prod_type, Data.mix, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I))]
  exact Finset.sum_le_sum fun k _ => h k

/-- The triangular square inequality, center/triangular.md, (1). -/
theorem Data.Valid.square_le [Fintype C] (hD : D.Valid)
    {w w' w'' : I × C → Table I C → ℝ}
    (h1 : ∀ κ, Smooth κ (w κ) (w' κ)) (h2 : ∀ κ, Smooth κ (w' κ) (w'' κ))
    (ht : ∀ κ l, κ ≠ l → ∃ O : Set (Table I C), MeasurableSet O ∧
      (∀ z t, Function.update z κ t ∈ O ↔ z ∈ O) ∧
      (∀ z t, Function.update z l t ∈ O ↔ z ∈ O) ∧
      (∀ z ∈ O, ∀ t, w κ (Function.update z l t) = w κ z ∧
        w' κ (Function.update z l t) = w' κ z) ∧
      (∀ z, z ∉ O → ∀ t, w l (Function.update z κ t) = w l z ∧
        w' l (Function.update z κ t) = w' l z)) :
    ∑ κ, ∫ z, D.cost κ (w κ) (w' κ) z ∂D.law ≤
      ∫ z, (∑ κ, D.flux κ (w κ) (w' κ) z) ^ 2 ∂D.law := by
  let bond (κ : I × C) (z : Table I C) : ℝ := D.cost κ (w κ) (w' κ) z +
    2 * D.ease κ.1 * D.two κ.1 κ.1 z * w κ z ^ 2 +
    ∑ x, D.link κ.1 x * D.two κ.1 x z * w κ z ^ 2
  have hn (κ l : I × C) : D.Null fun z => D.cross κ l (w κ) (w' κ) (w l) (w' l) z +
      D.mix κ l (w κ) (w l) z - if κ = l then bond κ z else 0 := by
    by_cases h : κ = l
    · subst h
      refine (hD.null_self (h1 κ) (h2 κ)).congr fun z => ?_
      simp [bond, Data.mix, hD.link_self]
    · obtain ⟨O, hO, hκ, hl, hin, hout⟩ := ht κ l h
      refine (hD.null_apart h (h1 κ) (h1 l) hO hκ hl hin hout).congr fun z => ?_
      simp [h]
  have hs := hD.null_sum Finset.univ fun κ _ => hD.null_sum Finset.univ fun l _ => hn κ l
  have hcost (κ : I × C) : Tame (D.cost κ (w κ) (w' κ)) :=
    hD.tame_cost (h1 κ).tame (h1 κ).tame'
  have hflux (κ : I × C) : Tame (D.flux κ (w κ) (w' κ)) :=
    hD.tame_flux (h1 κ).tame (h1 κ).tame'
  have hleft : Tame fun z => ∑ κ, D.cost κ (w κ) (w' κ) z := .sum _ fun κ _ => hcost κ
  have hright : Tame fun z => (∑ κ, D.flux κ (w κ) (w' κ) z) ^ 2 :=
    (Tame.sum _ fun κ _ => hflux κ).pow 2
  rw [← integral_finsetSum _ fun κ _ => (hcost κ).integrable hD, ← sub_nonneg,
    ← integral_sub (hright.integrable hD) (hleft.integrable hD), ← hs.zero]
  refine integral_mono (hs.tame.integrable hD) ((hright.sub hleft).integrable hD) fun z => ?_
  have h3 := hD.sum_cross_le w w' z
  have h4 := hD.sum_mix_le w z
  have h5 : 0 ≤ ∑ κ : I × C, 2 * D.ease κ.1 * D.two κ.1 κ.1 z * w κ z ^ 2 :=
    Finset.sum_nonneg fun κ _ => mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (hD.ease_nonneg _)) (hD.two_nonneg _ _ z)) (sq_nonneg _)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, bond]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
