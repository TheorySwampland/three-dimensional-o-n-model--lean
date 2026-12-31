module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Product

/-! Compare each weighted conditional spin law with its local redraw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Reflect.Trial

namespace Exterior

variable (e : Exterior ν P R u)

/-- Absolute deviation of the same-word trial density. -/
def deviation (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (x : Word A R) : ℝ :=
  ∫ σ, |stageRatio P μ u t (box u) x x σ - 1| ∂(e.post x).toMeasure

theorem stage_deviation (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R) (t : ℕ) (x : Word A R) :
    e.deviation μ t x ≤ 2 * ∑ i ∈ box u,
      ∫ σ, |stepRatio P μ t (future R u t i) i x x σ - 1| ∂(e.post x).toMeasure := by
  let ρ := (e.post x).toMeasure
  let f (i : Site) := stepRatio P μ t (future R u t i) i x x
  let g := stageRatio P μ u t (box u) x x
  have hf (i : Site) : Integrable (fun σ => |f i σ - 1|) ρ := by
    obtain ⟨_,hb⟩ := stepRatio_bounds h μ t (future R u t i) i
    exact (((hb x x).1.integrable ρ).sub (integrable_const 1)).abs
  have hg : Integrable g ρ := integrable_observable (stageRatio_bounded h μ u t (box u) x x) _
  have hs := integrable_finsetSum (box u) fun i _ => hf i
  have hi := hg.sub (integrable_const 1)
  refine (integral_mono hi.abs (hi.add (hs.const_mul 2)) fun σ =>
    Reflect.Trial.prod_abs (fun i => f i σ) (fun i => ?_) (box u)).trans_eq ?_
  · obtain ⟨_,hb⟩ := stepRatio_bounds h μ t (future R u t i) i
    exact ((hb x x).2 σ).le
  have he : (∫ σ, g σ ∂ρ) = 1 := e.mean hν h μ hu (stage_full u t) x x
  rw [integral_add' hi (hs.const_mul 2),integral_sub' hg (integrable_const 1),
    he,integral_const,probReal_univ,one_smul,sub_self,zero_add,integral_const_mul,
    integral_finsetSum _ fun i _ => hf i]

theorem draw_test (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (t : ℕ) (x : Word A R) {F : Ω → ℝ}
    {B : ℝ} (hF : Stress.Fixed.Gap.Report.Test F B) :
    |(∫ σ, F σ ∂e.updated μ t x x) - ∫ σ, F σ ∂(e.post x).toMeasure| ≤
      B * e.deviation μ t x := by
  let ρ := (e.post x).toMeasure
  let g := stageRatio P μ u t (box u) x x
  obtain ⟨hm,C,hC⟩ := stageRatio_bounded h μ u t (box u) x x
  have hg : Stress.Fixed.Gap.Report.Test g C := ⟨hm,hC⟩
  rw [e.integral h,← integral_sub ((hg.mul hF).integrable ρ) (hF.integrable ρ),
    deviation,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((((hg.integrable ρ).sub (integrable_const 1)).abs).const_mul B)
    (.of_forall fun σ => ?_))
  change |g σ * F σ - F σ| ≤ B * |g σ - 1|
  rw [← sub_one_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hF.2 _) (abs_nonneg _)

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
