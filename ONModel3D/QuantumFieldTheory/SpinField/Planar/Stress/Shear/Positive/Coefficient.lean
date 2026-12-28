module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Change

/-! Testing equal-length differences against bounded radial vectors.
Passage to a pointwise limit of such coefficients does not need any
bound uniform in the approximating family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open Fixed (polarization)

abbrev ScalarPair := Point 2 → Point 2 → ℝ

/-- Two nonzero, separated magnetic arguments in inverted coordinates. -/
def Proper (p q : Point 2) : Prop := p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q

/-- The reader can depend on the scale. Convergence of the first
three radial coefficients individually is not required. -/
def Tested (K : Kernel 2) (Δ : ℝ) (F : ScalarPair) : Prop :=
  ∃ (V : ℝ → Magnetic K Δ) (C : ℝ), (∀ᶠ h in 𝓝[>] 0, ‖V h‖ ≤ C) ∧
    ∀ p q x y : Point 2, Proper p q → Proper x y → radius (half p q) = radius (half x y) →
      Tendsto (fun h => ⟪V h, change K Δ p q x y h⟫) (𝓝[>] 0) (𝓝 (F p q - F x y))

/-- The pointwise closure includes limits of finite magnetic readings. -/
def Accessible (K : Kernel 2) (Δ : ℝ) (F : ScalarPair) : Prop :=
  F ∈ closure {f | Tested K Δ f}

variable {p q x y : Point 2} {r : ℝ} {F : ScalarPair}

theorem proper_diameter (hp : p ≠ 0) : Proper p (-p) :=
  ⟨hp, neg_ne_zero.mpr hp, fun e => hp (neg_eq_self.mp e.symm)⟩

theorem half_diameter (p : Point 2) : half p (-p) = p := by
  rw [half, sub_neg_eq_add, ← two_smul ℝ, smul_smul, one_div,
    inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), one_smul]

theorem Accessible.agree (hf : Accessible K Δ F) (hp : Proper p q) (hx : Proper x y)
    (he : radius (half p q) = radius (half x y))
    (hz : Tendsto (change K Δ p q x y) (𝓝[>] 0) (𝓝 0)) : F p q = F x y := by
  have cont (p q : Point 2) : Continuous fun f : ScalarPair => f p q :=
    (continuous_apply q).comp (continuous_apply p)
  refine closure_minimal (t := {f : ScalarPair | f p q = f x y}) ?_
    (isClosed_eq (cont _ _) (cont _ _)) hf
  rintro f ⟨V, C, hb, hlim⟩
  have hzero : Tendsto (fun h => ⟪V h, change K Δ p q x y h⟫) (𝓝[>] 0) (𝓝 0) := by
    have hh := hz.norm.const_mul C
    rw [norm_zero, mul_zero] at hh
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [hb] with t ht
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlim p q x y hp hx he) hzero)

theorem Accessible.center (hf : Accessible K Δ F)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : Proper p q) :
    F p q = F (half p q) (-(half p q)) :=
  hf.agree hp (proper_diameter (half_ne hp.2.2)) (by rw [half_diameter])
    (change_center hν hS h hp.1 hp.2.1 hp.2.2)

theorem Accessible.orthogonal (hf : Accessible K Δ F)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0)) (hr : 0 < r)
    {u v : Direction} (ho : u.val ⬝ᵥ v.val = 0) :
    F (r • u.val) (-(r • u.val)) = F (r • v.val) (-(r • v.val)) := by
  refine hf.agree (proper_diameter (smul_ne_zero hr.ne' (direction_ne u)))
    (proper_diameter (smul_ne_zero hr.ne' (direction_ne v))) ?_ (change_zero hc hb hr ho)
  rw [half_diameter, half_diameter, radius_smul hr.le, radius_smul hr.le, u.property, v.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
