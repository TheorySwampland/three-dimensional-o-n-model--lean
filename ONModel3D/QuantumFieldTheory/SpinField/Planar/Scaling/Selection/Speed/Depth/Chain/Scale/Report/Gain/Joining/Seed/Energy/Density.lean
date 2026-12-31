module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Grown
public import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A volume-sized moment order removes the exponential cost of local
density. Only polynomial growth of the reference moment norms is
needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Carrier.Contact (rate)
open Real (exp)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {U : Type} [MeasurableSpace U] {μ : Measure (U × Ω)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Ω} {L n k B : ℕ} {C : ℝ} {F : Ω → ℝ}

def Density (ν : ProbabilityMeasure Ω) (μ : Measure (U × Ω)) (L n : ℕ) (M : ℝ) :=
  ∀ X : Ω → ℝ, IsBoundedObservable X → DependsOn X (region 0 L (box n) : Set Site) →
    (∫ q, X q.2 ∂μ) ≤ M * Real.sqrt (∫ σ, X σ ^ 2 ∂ν.toMeasure)

theorem raise (h : IsBoundedObservable F) (k : ℕ) :
    IsBoundedObservable (fun σ => |F σ| ^ k) := by
  obtain ⟨hm,A,ha⟩ := h
  refine ⟨hm.abs.pow_const _,A^k,fun σ => ?_⟩
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha σ) k

theorem power (h : IsBoundedObservable F) (k : ℕ) :
    Integrable (fun q : U × Ω => |F q.2| ^ k) μ := by
  obtain ⟨hm,A,ha⟩ := raise h k
  exact (show Check (fun q : U × Ω => |F q.2| ^ k) A from
    ⟨hm.comp measurable_snd,fun q => ha _⟩).integrable _

theorem transfer {d : ℕ} (hd : 0 < d) (h : IsBoundedObservable F)
    (hl : DependsOn F (region 0 L (box n) : Set Site))
    (hw : Density ν μ L n (exp (d*C)))
    (hr : (∫ σ, |F σ|^(k*d*2) ∂ν.toMeasure) ≤ rate B (k*d*2)^(k*d*2)) :
    (∫ q, |F q.2| ^ k ∂μ) ≤ exp C * rate B (k*d*2)^k := by
  have hi : Integrable (fun q : U × Ω => (|F q.2| ^ k)^d) μ := by
    simp_rw [← pow_mul]
    exact power h _
  have hj : (∫ q, |F q.2| ^ k ∂μ)^d ≤ ∫ q, (|F q.2| ^ k)^d ∂μ :=
    (convexOn_pow (𝕜 := ℝ) d).map_integral_le (continuous_pow _).continuousOn isClosed_Ici
      (.of_forall fun _ => pow_nonneg (abs_nonneg _) _) (power h k) hi
  have hp := hw _ (raise h (k*d)) (fun _ _ he => by rw [hl he])
  simp_rw [← pow_mul] at hp hj
  have hb : 0 ≤ rate B (k*d*2) := by unfold rate; positivity
  refine (pow_le_pow_iff_left₀ (integral_nonneg fun q => pow_nonneg (abs_nonneg _) _)
    (by positivity) hd.ne').mp (hj.trans (hp.trans ?_))
  rw [mul_pow,← Real.exp_natCast_mul,← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact Real.sqrt_le_iff.mpr ⟨pow_nonneg hb _,by rw [← pow_mul]; exact hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
