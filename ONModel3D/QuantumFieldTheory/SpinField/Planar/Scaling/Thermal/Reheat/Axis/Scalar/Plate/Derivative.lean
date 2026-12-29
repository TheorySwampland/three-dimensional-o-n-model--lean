module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Dilation.Bound.Advance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Bracket

/-! Insert half the positive time in the tensor and spend the
remaining half on the analytic translation of the test. Each
derivative of the tensor then costs one inverse power of time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

def derivative (F : Entries) (i j k : Fin 3) (t : ℝ) (p : Probe) : ℂ :=
  (-(fderiv ℝ (F p.n p.label p.position i j) (axisPoint (-t)) (Rotation.axis k)) : ℝ)

private def displaced (F : Entries) (i j k : Fin 3) (t : ℝ) (p : Probe) (s : ℝ) : ℂ :=
  F p.n p.label p.position i j (axisPoint (-t) - s • Rotation.axis k)

private theorem offset_add (k : Fin 3) (t s : ℝ) :
    axisPoint (-t) - s • Rotation.axis k + offset k (t/4) s = axisPoint (-(t/2)) := by
  rw [offset,← add_assoc,sub_add_eq_add_sub,sub_add_cancel]
  have he (r : ℝ) : axisPoint r = r • Rotation.axis 0 := by
    rw [Rotation.axis,← Pi.single_smul,smul_eq_mul,mul_one]
    rfl
  rw [he,he,← add_smul,show -t+2*(t/4) = -(t/2) by ring]

private theorem offset_separate (p : Probe) (k : Fin 3) (ht : 0 < t) {s : ℝ}
    (hs : |s| < t/4) :
    Function.Injective (Fin.cons (axisPoint (-t) - s • Rotation.axis k) p.position) := by
  have hi := (move p (offset k (t/4) s) (offset_nonneg k hs)).separated (half_pos ht)
  refine Fin.cons_injective_iff.mpr ⟨?_,(Fin.cons_injective_iff.mp (p.separated ht)).2⟩
  rintro ⟨a,ha⟩
  apply (Fin.cons_injective_iff.mp hi).1
  exact ⟨a,(congrArg (· + offset k (t/4) s) ha).trans (offset_add k t s)⟩

theorem Estimate.derivative_bound (h : Estimate B F D) (hD : 0 < D)
    (hs : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    (hd : RegularAtProbes F) (ht : 0 < t) (i j k : Fin 3) :
    Bounded B.vector (derivative F i j k t) (64 * D * (t^4)⁻¹) := by
  obtain ⟨X,_,hX,he⟩ := (h (t/2) (half_pos ht) i j).exists (by positivity)
  have ha : 64 * D * (t^4)⁻¹ = 2 * (D * ((t/2)^3)⁻¹) / (t/4) := by field_simp; norm_num
  rw [ha]
  refine bounded_slope_of_le B k (show 0 < t/4 from by positivity) hX
    (g := displaced F i j k t) (fun p => ?_) (fun p s hst => ?_)
  · have h₁ := Stress.Insertion.Radial.through (hd p i j _ (p.separated ht)) (-Rotation.axis k)
    have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h₁
    unfold displaced derivative
    simpa only [smul_neg,sub_eq_add_neg,map_neg,Function.comp_def,
      Complex.ofRealCLM_apply,Complex.ofReal_neg] using h₂
  rw [cut_move B p k hst,he]
  have ha' := hs i j p.label p.position _ (offset_separate p k ht hst) (offset k (t/4) s)
  rw [offset_add] at ha'
  exact congrArg Complex.ofReal ha'.symm

theorem Estimate.bounds (h : Estimate B F D) (hD : 0 < D)
    (hs : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    (hd : RegularAtProbes F) : Bounds B F (192 * D) := by
  refine ⟨by positivity,?_,divergence_advance hs⟩
  intro t ht b
  have hsum : divergence F t = ∑ i, derivative F i 0 i t := by
    funext p
    simp only [divergence,Finset.sum_apply,derivative,← Complex.ofReal_sum,
      Finset.sum_neg_distrib]
  have he : Finsupp.linearCombination ℂ (divergence F t) b =
      ∑ i, Finsupp.linearCombination ℂ (derivative F i 0 i t) b := by
    rw [hsum]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    h.derivative_bound hD hs hd ht i 0 i b).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
