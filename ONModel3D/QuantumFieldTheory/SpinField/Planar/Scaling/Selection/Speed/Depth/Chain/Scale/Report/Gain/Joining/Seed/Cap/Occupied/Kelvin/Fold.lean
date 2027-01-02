module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Push

/-! Move the entire second array through the reflection, preserving the nested integration order even for an arbitrary exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Critical Network
open Finset hiding fold
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window
  (change_scale density integrate fused fold fold_mul fold_eq split)
open Precision.Visit (vacant vacant_integral vacant_value vacant_compact)
open Mobius.Table (monic push push_monic)
open scoped Classical

variable {n k : ℕ} (c : Point 2) (r : Spacing) (Δ : ℝ)
    {H : Mobius.Table → ℝ}

theorem fold_opposite {w : Fin n → Block} (hw : ∀ i, Clear c (w i))
    (hH : ∀ (a : ℝ) t, H (a • t) = H t * a) :
    fold vacant (inverted c r Δ ∘ w) H = fold vacant w (H ∘ opposite c r Δ) := by
  induction n generalizing H with
  | zero => rw [fold,fold,vacant_integral,vacant_integral,Function.comp_apply,map_one]
  | succ n ih =>
    let u := Fin.tail w
    let K := fun z => fold vacant (inverted c r Δ ∘ u) (fun t => H (z*t))
    have hk : ∀ (a : ℝ) z, K (a • z) = K z * a := by
      intro a z
      simp only [K,smul_mul_assoc,hH,fold_mul]
    change integrate (inverted c r Δ (w 0)) K =
      integrate (w 0) (fun z => fold vacant u (fun t => H (opposite c r Δ (z*t))))
    rw [integral_opposite c r Δ (hw 0) hk]
    refine congrArg (integrate (w 0)) (funext fun z => ?_)
    have ht (i) : Clear c (u i) := hw i.succ
    have hs : ∀ (a : ℝ) t, H (opposite c r Δ z * (a • t)) =
        H (opposite c r Δ z * t) * a := fun a t => by rw [mul_smul_comm,hH]
    simpa only [Function.comp_apply,K,Function.comp_def,map_mul] using
      ih ht (H := fun t => H (opposite c r Δ z * t)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
