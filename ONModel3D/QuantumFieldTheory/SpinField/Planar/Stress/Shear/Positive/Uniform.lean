module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Box

/-! Uniform powers on compact families follow from radial comparison
at a single common reference width. Constants in intermediate
exterior word estimates need not be uniform. -/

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


variable {r α : ℝ} {J : Set Points}

theorem odd_balanced (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {p q : Point 2} (hp : Fits p q r) :
    Balanced r (oddPart K Δ p q) (oddPart K Δ p q) := by
  have h {x y : Point 2} (hx : Fits x y r) :
      Balanced r (oddPart K Δ p q) (scaled K Δ x y) :=
    (scaled_cross hc hp hx).sub (scaled_cross hc hp.reverse hx)
  exact (h hp).symm.sub (h hp.reverse).symm

theorem even_balanced (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {v : Points} (hv : Frame v r) :
    Balanced r (even K Δ v.1 v.2) (even K Δ v.1 v.2) := by
  have h {x y : Point 2} (hx : Fits x y r) :
      Balanced r (even K Δ v.1 v.2) (scaled K Δ x y) :=
    ((scaled_cross hc hv.fits hx).add (scaled_cross hc hv.fits.reverse hx)).sub
      ((scaled_cross hc hv.diameter hx).smul 2)
  exact ((h hv.fits).symm.add (h hv.fits.reverse).symm).sub ((h hv.diameter).symm.smul 2)

def UniformPower {E : Type*} [Norm E] (J : Set Points) (f : Points → ℝ → E) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ J, ‖f v t‖ ≤ C * t ^ α

theorem uniform_power {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Points → ℝ → E} (hJ : IsCompact J) (hr : 0 < r)
    (hb : ∀ v ∈ J, Balanced r (f v) (f v)) (hp : ∀ v ∈ J, PowerBound (f v) α)
    (hc : ∀ t : ℝ, 0 < t → t ≤ r → ∀ v ∈ J, ContinuousAt (fun z => f z t) v) :
    UniformPower J f α := by
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn
    (show ContinuousOn (fun z => f z s) J from fun v hv => (hc s hs hs'.le v hv).continuousWithinAt)
  refine ⟨(|C|+1) / s^α, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht v hv
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos ht.1 α)]
  exact ((hp v hv).compare (hb v hv) ht.1 ht.2.le hs').trans
    (div_le_div_of_nonneg_right ((hC v hv).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))) (by positivity))

theorem odd_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsCompact J) (hP : Regular J) :
    UniformPower J (fun v => oddPart K Δ v.1 v.2) (2*Δ+1) := by
  obtain ⟨r,hr,_,hf⟩ := exists_frame hJ hP
  have hc := magneticExtension_conformal hν hS h
  exact uniform_power hJ hr (fun _ hv => odd_balanced hc (hf _ hv).fits)
    (fun _ hv => odd_bound hν hS h (hP _ hv))
    (fun _ ht htr _ hv => odd_continuous hc (hf _ hv) ht htr)

theorem even_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsCompact J) (hP : Regular J) :
    UniformPower J (fun v => even K Δ v.1 v.2) (2*Δ+2) := by
  obtain ⟨r,hr,_,hf⟩ := exists_frame hJ hP
  have hc := magneticExtension_conformal hν hS h
  exact uniform_power hJ hr (fun _ hv => even_balanced hc (hf _ hv))
    (fun _ hv => even_bound hν hS h (hP _ hv))
    (fun _ ht htr _ hv => even_continuous hc (hf _ hv) ht htr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
