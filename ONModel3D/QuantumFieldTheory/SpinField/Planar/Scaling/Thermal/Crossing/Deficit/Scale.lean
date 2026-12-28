module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The contact branch scales with dimension three halves. It is
unique in a fixed probe unit. A twist bound therefore gives strict
negativity at every other critical cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Magnetic (kernel)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {P Q : FieldLaw 2}
    {Δ : ℝ}

theorem contact_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (hz : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = 0) :
    Scales Q (3/2) := by
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  refine Equator.Law.scales_of_separated hν hS hf hQ ?_ (Equator.Law.read_dilation hm.1 hk ?_)
  · intro r
    have he := variance_of_contact hν hS hf hQ hz (Dilation.probe r f)
    have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    have hi : (∫ x, Dilation.probe r f x ^ 2) = (r.val ^ 3)⁻¹ * (∫ x, f x ^ 2) := by
      simpa only [smul_eq_mul,hd] using!
        Measure.integral_comp_smul_of_nonneg volume (fun x => f x ^ 2) r.val (hR := r.property.le)
    apply mul_left_cancel₀ (Selection.Observation.probe_square_ne_zero hf)
    rw [he,hi,← Real.rpow_mul_natCast r.property.le,
      show ((3:ℝ)/2-3) * ↑(2:ℕ) = -↑(3:ℕ) by norm_num,
      Real.rpow_neg r.property.le,Real.rpow_natCast,mul_comm]
  · intro n l x hx r
    cases n with
    | zero =>
      rw [show r.val • x = x from Subsingleton.elim _ _]
      simp
    | succ n =>
      have hi : Function.Injective (r.val • x) := fun _ _ h =>
        hx (smul_right_injective _ r.property.ne' h)
      rw [word_zero_of_contact hν hS hf hQ hz (Nat.succ_pos n) l _ hi,
        word_zero_of_contact hν hS hf hQ hz (Nat.succ_pos n) l _ hx,mul_zero]

theorem contact_unique (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hP : P ∈ clusterLaws ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (hp : ∀ x y : Point 2, x ≠ y → kernel P 2 ![0,0] ![x,y] = 0)
    (hq : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = 0) :
    P = Q := by
  apply Equator.Magnetic.eq_of_kernel hν hS hf hP hQ
  intro n l x hx
  cases n with
  | zero =>
    obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hP
    obtain ⟨_,_,hn,hj,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
    have h₁ := FirstZero.Ball.word_limit hm.1 hk l hx
      Rotation.radius_tendsto (Rotation.probes_bump x)
    have h₂ := FirstZero.Ball.word_limit hn.1 hj l hx
      Rotation.radius_tendsto (Rotation.probes_bump x)
    apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    exact Eventually.of_forall fun _ => by simp [FirstZero.Ball.RealWord,mixedMoment]
  | succ n =>
    rw [word_zero_of_contact hν hS hf hP hp (Nat.succ_pos n) l _ hx,
      word_zero_of_contact hν hS hf hQ hq (Nat.succ_pos n) l _ hx]

theorem strict_of_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f)
    (hs : Scales Q Δ) (hd : Δ ≠ 3/2) :
    HasNonGaussianMarginal Q ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
        fourthCumulant Q e g < 0 := by
  by_contra hn
  have hz (x y : Point 2) (hxy : x ≠ y) : kernel Q 2 ![0,0] ![x,y] = 0 :=
    Classical.byContradiction fun h => hn (strict_of_pair hν hS hf ht hQ hxy h)
  exact hd ((Equator.Law.dimension_eq hν hS hf hQ hs).symm.trans
    (Equator.Law.dimension_eq hν hS hf hQ (contact_scales hν hS hf hQ hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
