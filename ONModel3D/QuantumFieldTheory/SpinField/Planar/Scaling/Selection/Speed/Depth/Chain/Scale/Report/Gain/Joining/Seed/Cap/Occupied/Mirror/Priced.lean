module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Sum
import Mathlib.Tactic.Ring

/-! Evaluate both unmarked tables together at the genuine input, retaining all interactions between the two exterior copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {V : Finset Site}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

open Equator.Rigid (normalizedLaw)
open Occupied.Window (paired)
open Translation.Placement (Index Decoder)
variable {Δ : ℝ} {Q : FieldLaw 2} {v : Site} {K R : ℕ} (hk : 2 ≤ K)
    (a : Decoder Index (Word A m)) (t : Site → Word A m → ℝ)
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) P)
    (q : Word A m → E) (ψ : P →L[ℝ] P →L[ℝ] ℝ)

theorem priced (hQ : Stress.ConformalLaw Q Δ) (N : ℕ)
    (he : ∀ x y : ↥V → Word A m,
      ψ (O (fun i => q (x i))) (O (fun i => q (y i))) =
        pair (normalizedLaw Q) Δ m R v N (pattern a Δ R v hk x) (pattern a Δ R v hk y)) :
    ψ (O (fun i => mixture q t i.val)) (O (fun i => mixture q t i.val)) =
      Occupied.Window.paired a (normalizedLaw Q) Δ R v hk V t := by
  rw [weighted,partition hk a t hQ N]
  rw [map_sum ψ,_root_.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul ψ,_root_.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
