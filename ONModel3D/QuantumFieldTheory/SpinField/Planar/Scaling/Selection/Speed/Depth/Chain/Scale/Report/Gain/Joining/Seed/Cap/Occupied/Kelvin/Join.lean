module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Law

/-! Fuse the two arrays into one compact moment before applying Fubini. No regularity with the first array frozen at a prescribed point is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Critical Network
open Finset hiding fold
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window
  (change_scale density integrate fused fold fold_mul fold_eq split moment fused_compact fused_value)
open Precision.Visit (vacant vacant_integral vacant_value vacant_compact)
open Mobius.Table (monic push push_monic)
open scoped Classical

variable {n k : ℕ} (c : Point 2) (r : Spacing) (Δ : ℝ)
    {H : Mobius.Table → ℝ}

theorem fold_pair (p : Fin n → Block) (q : Fin k → Block) (H : Mobius.Table → ℝ)
    (hi : Integrable (density (fused (fused vacant q) p) H)) :
    fold vacant p (fun x => fold vacant q (fun y => H (x*y))) =
      integrate (fused (fused vacant q) p) H := by
  induction n generalizing H with
  | zero =>
    rw [fold,vacant_integral]
    simp only [one_mul]
    exact fold_eq _ _ _ hi
  | succ n ih =>
    rw [fused] at hi ⊢
    obtain ⟨hs,he⟩ := Letter.Period.Magnetic.Initial.Window.split _ _ _ hi
    rw [he,fold,integrate]
    refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    rw [← ih _ _ hx]
    simp only [density,mul_assoc,fold_mul]

theorem fold_pair_field (p : Fin n → Block) (q : Fin k → Block)
    {μ : FieldLaw 2} {K : Interaction.Kernel 2}
    (hs : Mobius.Table.Symmetric K) (hp : RepresentsCompactMoments μ K)
    (hu : ∀ i, (p i).compact) (hv : ∀ j, (q j).compact) :
    fold vacant p (fun x => fold vacant q (fun y => Mobius.Table.value K (x*y))) =
      ∫ ω, (∏ i, (p i).value ω) * (∏ j, (q j).value ω) ∂μ.toMeasure := by
  obtain ⟨hi,he⟩ := moment hs hp (fused_compact (fused_compact vacant_compact hv) hu)
  rw [fold_pair p q _ hi,he]
  simp only [fused_value,vacant_value,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
