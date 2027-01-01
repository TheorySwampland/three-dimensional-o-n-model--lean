module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.History

/-! The output of a single marked row is the exact coefficient of the paid seed, with the terminal width already removed. Scaling the source and the insertion variable restores the full power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

theorem marked_reverse (hP : ∀ l j, j ≠ 0 → P l j = 0) (n : ℕ) :
    Seed.project F u r X ((marked D).reverse (fun l => P l 0 (fun _ => v)) n) =
      Seed.coeff (D.recipe S) P (1,v) n := by
  rw [reverse,← Shuffle.seed]
  simp only [Shuffle.coefficient,Shuffle.final,Shuffle.evaluate,Shuffle.splitAt,map_sum,map_smul,
    marked_history D P v hP,marked_exit D S]
  rfl

theorem marked_scaled (hP : ∀ l j, j ≠ 0 → P l j = 0) (t : ℝ) (n : ℕ) :
    Seed.coeff (D.recipe S) P (t,t • v) n =
      t^n • Seed.project F u r X ((marked D).reverse (fun l => P l 0 (fun _ => v)) n) := by
  have hv : (t,t • v) = t • ((1,v) : ℝ × V) := Prod.ext (mul_one t).symm rfl
  rw [marked_reverse D S P v hP,hv,Seed.coeff,Seed.coeff]
  change Seed.series (D.recipe S) P n
    (fun j => (fun _ : Fin n => t) j • ((1,v) : ℝ × V)) = _
  rw [ContinuousMultilinearMap.map_smul_univ,prod_const,card_univ,Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
