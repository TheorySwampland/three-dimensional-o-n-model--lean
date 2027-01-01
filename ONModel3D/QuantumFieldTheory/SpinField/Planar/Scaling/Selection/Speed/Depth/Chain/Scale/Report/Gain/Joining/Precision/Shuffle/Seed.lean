module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Total

/-! Use the very same labelled recipe coefficients that define the absolutely convergent activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H L : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

open Acceleration.Start (Recipe)
open Precision.Seed (Inputs)

def program (D : Operation G) (X : Inputs V G) (v : V) (l k m : ℕ) :=
  Precision.Seed.jet D (X l) k m (fun _ => v)

theorem program_follows (D : Operation G) (X : Inputs V G) (v : V) (l n : ℕ) :
    follows n D (program D X v l) :=
  fun k _ m => Precision.Seed.next D (X l) k m (fun _ => v)

def terminal (T : Recipe V G H) (n k : ℕ) := (T.read n k).toLinearMap

theorem seed (T : Recipe V G H) (X : Inputs V G) (t : ℝ) (v : V) (n : ℕ) :
    coefficient t (terminal T n) (program (T.run n) X v) n = Precision.Seed.coeff T X (t,v) n := by
  rw [Precision.Seed.coeff,Precision.Seed.series,Acceleration.Start.collect_eval]
  simp only [Precision.Seed.row_eval]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
