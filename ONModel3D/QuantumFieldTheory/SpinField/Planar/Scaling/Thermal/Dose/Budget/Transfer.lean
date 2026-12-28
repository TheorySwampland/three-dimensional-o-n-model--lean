module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Stage

/-! Uniform outward comparison for every centered scalar template.
The budget depends only on the comparison constants and the initial
prediction, even for an arbitrarily long sequence of doublings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget

open Critical MeasureTheory NonGaussian Stress.Fixed
open Scalar (Test Bound size reference meter remove)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {S : LatticeFamily} {f : RealTest} {s : Set ℝ}
  {r n j k K : ℕ} {B C L U V ε : ℝ}

theorem initial (hb : Bound ν k C U L) (hc : Choice ν U L ε K)
    (hT : Test ν r F) (hr : k ≤ r) :
    let X := C * (K:ℝ)^3 * size ν r F
    Stage ν r (K*r) 0 F ((1+L*U)*X) L ε ((L + 2*(L*ε)*(1+L*U))*X) := by
  intro X
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg hb.basic.le (by positivity)) (Scalar.size_nonneg ..)
  have hm : |meter ν (K*r) F| ≤ L * X :=
    (hb.pair _ hr _ (Nat.le_mul_of_pos_left _ hc.radius) _ hT).trans
      (mul_le_mul_of_nonneg_left (hb.start K _ hr _ (Nat.le_mul_of_pos_left _ hc.radius)
        le_rfl _ hT) hb.test.le)
  constructor
  · rw [Nat.cast_zero,zero_add,div_one]
    linarith only [hm]
  intro j hj hj' a ha _
  have ht := Scalar.remove_size hT.scalar.bounded ν (meter ν (K*r) F) j
  have h₁ : size ν j F ≤ X := hb.start K _ hr _ hj hj' _ hT
  have h₂ := mul_le_mul hm (hb.anchor _ (hr.trans hj)) (Scalar.size_nonneg ..)
    (mul_nonneg hb.test.le hX)
  rw [show a = 0 by omega,weight,price]
  norm_num
  linarith only [ht,h₁,h₂]

theorem stages (hb : Bound ν k C U L) (hc : Choice ν U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F) (hr : k ≤ r) (i : ℕ) :
    let X := C * (K:ℝ)^3 * size ν r F
    Stage ν r (2^i*(K*r)) i F ((1+L*U)*X) L ε ((L + 2*(L*ε)*(1+L*U))*X) := by
  induction i with
  | zero => simpa only [pow_zero,one_mul] using initial hb hc hT hr
  | succ i ih =>
    rw [pow_succ' (2:ℕ) i,mul_assoc 2 (2^i) (K*r)]
    have hL := hb.test
    have hU := hb.unit
    have hC := hb.basic
    have hs := Scalar.size_nonneg ν r F
    exact ih.advance hb hc hν hT hr (Nat.le_mul_of_pos_left _ (by positivity)) (by positivity)

theorem all_scales (hb : Bound ν k C U L) (hc : Choice ν U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : k ≤ r) (hj : r ≤ j) :
    let D := ε*(1+L*U) + (L+2*(L*ε)*(1+L*U))*U
    size ν j F ≤ (max 1 D * (C * (K:ℝ)^3)) * size ν r F := by
  intro D
  have hL := hb.test
  have hU := hb.unit
  have hC := hb.basic
  have hε := hc.positive
  have hs := Scalar.size_nonneg ν r F
  let X := C * (K:ℝ)^3 * size ν r F
  have hX : 0 ≤ X := by unfold X; positivity
  rw [mul_assoc (max ..)]
  rcases le_total j (K*r) with h | h
  · exact (hb.start K _ hr _ hj h _ hT).trans (le_mul_of_one_le_left hX (le_max_left ..))
  have hp : 0 < ((K*r:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hc.radius (by have := hb.threshold; omega))
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div hp).mpr (Nat.cast_le.mpr h))
    (one_lt_two (α := ℝ))
  rw [pow_succ',div_lt_iff₀ hp,mul_assoc] at hi'
  have ht : 2^i*(K*r) ≤ j := by exact_mod_cast (le_div_iff₀ hp).mp hi
  have ht' : j ≤ 2*(2^i*(K*r)) := by exact_mod_cast hi'.le
  have st := stages hb hc hν hT hr i
  let Y := (1+L*U)*X
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hm : |meter ν (2^i*(K*r)) F| ≤ (L+2*(L*ε)*(1+L*U))*X :=
    (le_add_of_nonneg_right (show 0 ≤ 2 * (L*ε) * Y / ((i:ℝ)+1) by positivity)).trans st.1
  have he := st.remainder hc hν hT (hb.threshold.trans hr)
    (Nat.le_mul_of_pos_left _ (by positivity)) hY j ht ht'
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (price_le hY i) hε.le)
  have h₂ := mul_le_mul hm (hb.anchor j (hr.trans hj)) (Scalar.size_nonneg ..) (by positivity)
  refine (Scalar.restore hT.scalar.bounded ν (meter ν (2^i*(K*r)) F) j).trans ?_
  refine (add_le_add h₁ h₂).trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hX))
  change ε * ((1+L*U)*X) + ((L+2*(L*ε)*(1+L*U))*X)*U = D*X
  unfold D
  ring

theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist) (hc : Eliminates ν) :
    ∃ (k : ℕ) (D : ℝ), 0 < D ∧ ∀ l m, k ≤ l → l ≤ m → ∀ F : Observable, IsScalarProbe F →
      DependsOn F (box (l/2) : Set Site) → (∫ σ, F σ ∂ν.toMeasure) = 0 →
      prediction F m ≤ D * (Unit.p ν m / Unit.p ν l) * prediction F l := by
  obtain ⟨k,C,U,L,h⟩ := Scalar.bound hν hS hf hs he ht
  obtain ⟨ε,K,hd⟩ := hc.choose h.unit h.test
  let A := ε*(1+L*U) + (L+2*(L*ε)*(1+L*U))*U
  let D := max 1 A * (C * (K:ℝ)^3)
  have hD : 0 < D := mul_pos (zero_lt_one.trans_le (le_max_left ..))
    (mul_pos h.basic (pow_pos (Nat.cast_pos.mpr hd.radius) _))
  refine ⟨k,D,hD,fun l m hl hm F hF hs he => ?_⟩
  have hh : size ν m F ≤ D * size ν l F := all_scales h hd hν ⟨hF,hs,he⟩ hl hm
  rw [size,div_le_iff₀ (Unit.p_pos hν m),size] at hh
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
