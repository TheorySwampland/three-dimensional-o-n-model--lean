module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Update
import Mathlib.Tactic.Ring

/-! The log of the report tilt contributes exactly once to the joint
score. All conditional updates use the same weighted sample. -/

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

open Real (exp)

def reading (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t : ℕ) (i : Site) (x : Word A R) : Ω → ℝ :=
  stepScore P μ t (future R u t i) i x

def base (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (u t : ℕ) (x z : Word A R) (σ : Ω) : ℝ :=
  (∑ i ∈ box u, reading P μ u t i x σ) - load P (Carrier.extend z) (box u) σ

theorem ratio (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (hu : u ≤ R) (t : ℕ) {x z : Word A R}
    (hx : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend z j) (σ : Ω) :
    stageRatio P μ u t (box u) x z σ * exp (base P μ u t x z σ) =
      P.weight x σ / P.weight z σ := by
  have ht (i : Site) : stepRatio P μ t (future R u t i) i x z σ ≠ 0 := by
    obtain ⟨_,hb⟩ := stepRatio_bounds h μ t (future R u t i) i
    exact ((hb x z).2 σ).ne'
  apply Real.log_injOn_pos (mul_pos (stageRatio_pos h μ u t (box u) x z σ) (Real.exp_pos _))
    (div_pos (P.weight_pos ..) (P.weight_pos ..))
  rw [Real.log_mul (stageRatio_pos h μ u t (box u) x z σ).ne' (Real.exp_pos _).ne',
    Real.log_exp,weight_ratio_log P hu hx,base,← sum_increments P hu t,
    stageRatio,Real.log_prod fun i _ => ht i,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [reading,stepScore_eq h]
  ring

namespace Exterior

variable {e : Exterior ν P R u} {q W : Word A R → ℝ}

/-- Joint law on a fixed chart. W includes the log of the local factors
in the record. The same exterior factor works for all record values. -/
def Weighted (e : Exterior ν P R u) (q W : Word A R → ℝ) : Prop :=
  ∃ G : Ω → ℝ, ∀ x (F : Ω → ℝ),
    q x * (∫ σ, F σ ∂(e.post x).toMeasure) =
      ∫ σ, G σ * exp (W x) * P.weight x σ * F σ ∂ν.toMeasure

theorem Weighted.exact (hw : e.Weighted q W) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R) (t : ℕ)
    {x z : Word A R} (hz : 0 < q z)
    (hx : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend z j) :
    (∫ σ, exp (base P μ u t x z σ + (W x - W z)) ∂e.updated μ t x z) = q x / q z := by
  obtain ⟨G,hG⟩ := hw
  have hm := hG x (fun _ => 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at hm
  rw [e.integral h,eq_div_iff hz.ne',mul_comm,hG,hm]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Real.exp_add,← mul_assoc (stageRatio _ _ _ _ _ _ _ _),ratio h μ hu t hx,Real.exp_sub]
  calc
    _ = G σ * exp (W x) * P.weight x σ *
        ((P.weight z σ / P.weight z σ) * (exp (W z) / exp (W z))) := by ring
    _ = _ := by rw [div_self (P.weight_pos ..).ne',div_self (Real.exp_pos _).ne',mul_one,mul_one]

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
