module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Cost

/-! The complete projected posterior prices an arbitrary collection
of unseen angles against one prediction per short visible mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

variable {A W : Type} [Fintype A] [Fintype W] [MeasurableSpace A] [MeasurableSpace W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass W]
    {Λ Γ T : Finset Site} {R L : ℕ} {w : Weight Λ W}
    {P : Sensor A 0 L} {D H : Evidence W} {E : Evidence (Word A R)}

variable {p : Project Λ W A R Γ} {μ : Measure (Word A R × Ω)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure w.law]

namespace Project

open Carrier
open Reflect.Trial (key)
open Stress.Fixed.Construction.Mesh.Root.Block (tile)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable [Nonempty A] {n t : ℕ} {ε : ℝ} {i : Site}

def predict (p : Project Λ W A R Γ) (w : Weight Λ W) (H : Evidence W)
    (q : Word A R × Ω) (f : Ω → ℝ) : ℝ :=
  ∫ z, f (setup z).2 ∂p.reduced w H (record Γ q)

omit [Fintype A] [MeasurableSingletonClass A] [IsProbabilityMeasure w.law] in
theorem predict_key (h : p.Match H (short A R L t i (T ∩ Trace.window t i)))
    (q : Word A R × Ω) (f : Ω → ℝ) :
    p.predict w H (key L t T i q) f = p.predict w H q f := by
  unfold predict
  rw [← h.same (short_same q)]

omit [IsProbabilityMeasure w.law] [Nonempty A] [MeasurableSingletonClass A] in
theorem compare_local (hi : tile 0 L i ⊆ Γ) (q : Word A R × Ω)
    (he : row P Γ T q = p.reduced w D (record Γ q))
    (hc : Compare (p.reduced w D (record Γ q)) (p.reduced w H (record Γ q))
      (target L i) (ε/2)) {f : Ω → ℝ} (hf : Check f 1)
    (hd : DependsOn f (tile 0 L i : Set Site)) :
    |(∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) - p.predict w H q f| ≤ ε := by
  have hg : Check (fun z : Tape A R Γ => f (setup z).2) 1 := hf.comp setup_measurable.snd
  have hb := compare_abs hc zero_lt_one hg (target_reads hd)
  rw [mul_one,mul_div_cancel₀ _ two_ne_zero,← he] at hb
  have hr : Measurable (fun τ => record Γ (q.1,τ)) := (record_measurable (R := R) (A := A) Γ).comp
    (measurable_prodMk_left (x := q.1))
  rw [row,integral_map hr.aemeasurable hg.1.aestronglyMeasurable] at hb
  simp only [recovered hi hd] at hb
  exact hb

end Project

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
