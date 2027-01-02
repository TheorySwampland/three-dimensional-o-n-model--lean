module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Roll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Matrix

/-! The two signed encodings share their observable time zero. Synchronize this duplicated coordinate before identifying the action of the undisplaced solution on the full array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)


open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100
open Density.Graph.Exterior (roll sync)
variable {X Y G V H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {ρ : ℝ} {P : Family ℕ X (G →L[ℝ] Y)}
    {D : ℤ → Family ℕ X (X →L[ℝ] Y)}
    {Z : ℤ → Family ℕ X (X →L[ℝ] G)}
    {A : Family ℕ X (Both (X →L[ℝ] G))}
    {S S' : Family ℕ X (Both (X →L[ℝ] Y))}

theorem roll_zero (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (L : G →L[ℝ] Y) (x : Both (X →L[ℝ] G)) (a : ℤ) :
    branch a (roll X ρ 0 L x) = L.comp (branch a x) := by
  rw [Exterior.roll_read (show ρ ∈ Set.Ioc (0:ℝ) 1 from ⟨hρ.1,hρ.2.le⟩),add_zero,
    mul_inv_cancel₀ (Exterior.weight_pos hρ.1 a).ne',one_smul]

theorem packed (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hA : Shift.Encoded ρ Z A)
    (hS : Shift.Encoded ρ (fun j => P ⋄ Z j) S') :
    Close l w (Move.read sync S') (Series.apply (Move.read (roll X ρ 0) P) A) := by
  refine Close.of_diag fun s n x => ?_
  rw [Series.apply,Series.diag]
  let f := fun i => roll X ρ 0 (P s i (fun _ => x)) (A s (n-i) (fun _ => x))
  change sync (S' s n (fun _ => x)) = ∑ i ∈ range (n+1), f i
  have hfix : sync (∑ i ∈ range (n+1), f i) = ∑ i ∈ range (n+1), f i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => Exterior.sync_fixed
      (Exterior.roll_matched (show ρ ∈ Set.Ioc (0:ℝ) 1 from ⟨hρ.1,hρ.2.le⟩) ..)
  have he := Exterior.sync_matched (∑ i ∈ range (n+1), f i)
  rw [hfix] at he
  refine Exterior.both_ext (Exterior.sync_matched _) he fun a => ?_
  have h₁ : branch a (S' s n (fun _ => x)) =
      ρ^a.natAbs • (P ⋄ Z a) s n (fun _ => x) := hS s n _ a
  rw [Exterior.sync_read,h₁,Series.chain,Series.diag,Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [roll_zero hρ,hA s (n-i) _ a,ContinuousLinearMap.comp_smul]
  rfl

theorem synchronized (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hw : PositiveScale l w)
    (hA : Shift.Encoded ρ Z A) (hD : Shift.Encoded ρ D S)
    (hS : Shift.Encoded ρ (fun j => P ⋄ Z j) S') (hm : Modulo l w v S S') :
    Shift.Encoded ρ D (Move.read sync S) ∧
      Modulo l w v (Move.read sync S) (Series.apply (Move.read (roll X ρ 0) P) A) :=
  by
    constructor
    · intro s n x j
      exact (Exterior.sync_read (S s n x) j).trans (hD s n x j)
    have he := packed (l := l) (w := w) (P := P) (Z := Z) (S' := S') (A := A) hρ hA hS
    exact (Move.read_modulo (G := Both (X →L[ℝ] Y)) sync hw hm).trans (he.modulo v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
