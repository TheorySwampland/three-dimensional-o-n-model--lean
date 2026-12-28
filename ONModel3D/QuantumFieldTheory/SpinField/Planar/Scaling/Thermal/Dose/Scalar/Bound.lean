module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Meter

/-! Uniform comparison constants for the scalar elimination. They
come from the physical thermal denominator, the cylinder curvature,
and the single-bond mirror estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open Critical MeasureTheory NonGaussian Filter
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {r n k d : ℕ} {F : Observable} {C U A L : ℝ}

structure Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ) (C U L : ℝ) : Prop where
  threshold : 2 ≤ k
  basic : 0 < C
  unit : 0 < U
  test : 0 < L
  anchor : ∀ n ≥ k, size ν n (reference ν) ≤ U
  pair : ∀ r ≥ k, ∀ n ≥ r, ∀ F, Test ν r F → |meter ν n F| ≤ L * size ν n F
  start : ∀ d r, k ≤ r → ∀ n ≥ r, n ≤ d*r → ∀ F, Test ν r F →
    size ν n F ≤ C * (d:ℝ)^3 * size ν r F

private theorem scale (hA : 0 < A)
    (h : ∀ t m : ℕ, 0 < t → t ≤ m →
      (t:ℝ)^3 * Unit.p ν t ≤ A * ((m:ℝ)^3 * Unit.p ν m))
    (hr : 0 < r) (hn : r ≤ n) (hd : n ≤ d*r) :
    Unit.p ν r ≤ (A * (d:ℝ)^3) * Unit.p ν n := by
  have hd' : (n:ℝ) ≤ (d:ℝ)*r := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hr : (0:ℝ) < r) 3)
  refine (h r n hr hn).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 3) (Unit.p_nonneg ν n)) hA.le).trans_eq ?_
  ring

private theorem change (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (h : Test ν r F) (hr : 0 < r) (hn : r ≤ n)
    (ha : Unit.p ν r ≤ (A * (d:ℝ)^3) * Unit.p ν n) :
    size ν n F ≤ C*A * (d:ℝ)^3 * size ν r F := by
  rw [size,div_le_iff₀ (Unit.p_pos hν n)]
  refine (Transport.ordinary hC hr hn hc h.scalar.bounded h.support).trans ?_
  have he : prediction F r = size ν r F * Unit.p ν r :=
    (div_mul_cancel₀ _ (Unit.p_pos hν r).ne').symm
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (size_nonneg ..)) hC.le).trans_eq ?_
  ring

theorem bound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist) :
    ∃ k C U L, Bound ν k C U L := by
  obtain ⟨A,hA,ha⟩ := Exclusion.Wall.Response.cubic hν hS hf hs he
  obtain ⟨c,hc,hw⟩ := cost_inner ht
  obtain ⟨U,hU,hu⟩ := Exclusion.Wall.Response.mean_bound hν ht hA ha
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hu)
  have h₀ (n : ℕ) (hn : k ≤ n) : size ν n (reference ν) ≤ U := by
    have h := (hk n hn).2
    rw [Exclusion.Wall.Response.change_unit,prediction_smul,
      abs_of_pos (inv_pos.mpr (Unit.p_pos hν n)),inv_mul_eq_div] at h
    exact h
  let L := c^2 * U * (A * (20:ℝ)^3)^2
  refine ⟨k,c*A,U,L,(hk k le_rfl).1,mul_pos hc hA,hU,by unfold L; positivity,h₀,?_,?_⟩
  · intro r hr n hn F h
    have h₂ := (hk n (hr.trans hn)).1
    have hn' : 0 < n := by omega
    have ht' := scale hA ha hn' (show n ≤ 20*n by omega) (d := 20) le_rfl
    simp only [Nat.cast_ofNat] at ht'
    exact meter_bound hν hc (hw n h₂) hU (h₀ n (hr.trans hn)) ht' hn' hn h
  · intro d r hr n hn hd F h
    have hr' := (hk r hr).1
    exact change hν hc (hw r hr') h (by omega) hn (scale hA ha (by omega) hn hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
end
