module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Layer

/-! Read the contraction on the physical Taylor diagonal. Each signed period retains the measured column at that same period before the sum is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {X G E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}

variable {H V U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V} (L : V →L[ℝ] U)
local notation "Col" => Flow.Column X G
local notation "Lines" => Both (Flow.Column X G)
local notation "Out" => X →L[ℝ] U

variable {A : Family ℕ X H} {Z : ℤ → Family ℕ X (Flow.Column X G)}
    {S : Family ℕ X (Both (Flow.Column X G))}

def contribution (Y : ℤ → H →L[ℝ] G →L[ℝ] V)
    (A : Family ℕ X H) (Z : ℤ → Family ℕ X (Flow.Column X G))
    (s n : ℕ) (x : X) (j : ℤ) : X →L[ℝ] U :=
  ∑ i ∈ range (n+1),
    (L.comp (Y j (A s i (fun _ => x)))).comp (Z j s (n-i) (fun _ => x))

def readout (θ : ℝ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V)
    (A : Family ℕ X H) (S : Family ℕ X (Both (Flow.Column X G))) :
    Family ℕ X (X →L[ℝ] U) :=
  Series.apply (Move.read (contract L θ Y) A) S

private theorem action_bound {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Family ℕ X B} (M : H →L[ℝ] B →L[ℝ] W)
    (hA : BoundedCoeff l A) (hP : BoundedCoeff l P) :
    BoundedCoeff l (Series.apply (Move.read M A) P) := by
  have h : BoundedCoeff l (Move.read M A) := bounded_linear (G := B →L[ℝ] W) M hA
  exact Secant.apply_bounded h hP

theorem readout_bound (hA : BoundedCoeff l A) (hS : BoundedCoeff l S) :
    BoundedCoeff l (readout L θ Y A S) :=
  action_bound (B := Lines) (W := Out) (contract L θ Y) hA hS

variable (ht : 0 < θ) (hs : ∀ s n x j, branch j (S s n x) = θ^j.natAbs • Z j s n x)
include ht hs

theorem readout_sum [CompleteSpace U] (hY : PaidLayers θ Y) (A : Family ℕ X H)
    (s n : ℕ) (x : X) :
    HasSum (contribution L Y A Z s n x) (readout L θ Y A S s n (fun _ => x)) := by
  rw [readout,Series.apply,Series.diag]
  exact hasSum_sum (s := range (n+1)) fun i _ =>
    contract_at L hY ht (A s i (fun _ => x)) (S s (n-i) (fun _ => x))
      (fun j => Z j s (n-i) (fun _ => x)) (hs s (n-i) (fun _ => x))

theorem packet_value (A : Family ℕ X H) (s n : ℕ) (x : X) (i : ℕ) (j : ℤ) :
    packet L θ Y j (A s i (fun _ => x)) (S s (n-i) (fun _ => x)) =
      (L.comp (Y j (A s i (fun _ => x)))).comp (Z j s (n-i) (fun _ => x)) := by
  rw [packet_apply,hs,ContinuousLinearMap.comp_smul,inv_smul_smul₀ (pow_pos ht _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
