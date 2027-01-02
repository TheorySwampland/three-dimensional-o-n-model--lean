module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Transport

/-! Choose the coding block only after fixing the phase discount. The returned array has exact measured coordinates and one bounded congruence on the whole signed axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology


variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}


local notation "Op" => G →L[ℝ] G
local notation "Col" => Flow.Column X G
local notation "Line" => Flow.Seq (Flow.Column X G)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable [CompleteSpace G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Family ℕ X V} {o : V} {W : V → (G →L[ℝ] G)}
    {M : Family ℕ X (G →L[ℝ] G)}
    {Z : ℤ → Family ℕ X (Flow.Column X G)} {R : Family ℕ X (Flow.Column X G)}

def Recurs (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (M : Family ℕ X (G →L[ℝ] G)) (Z : ℤ → Family ℕ X (Flow.Column X G))
    (R : Family ℕ X (Flow.Column X G)) : Prop :=
  Close l w (Z 0) R ∧ ∀ k : ℕ, k ≠ 0 →
    ∃ A B, Encodes k (fun i => Z (i:ℤ)) A ∧ Encodes k (fun i => Z (-(i:ℤ))) B ∧
      BoundedCoeff l A ∧ BoundedCoeff l B ∧
      Modulo l w v (Move.read (Fold.advance k) A) (Series.product (act X) M A) ∧
      Modulo l w v B (Series.product (act X) M (Move.read (Fold.advance k) B))

theorem arrays (ht : θ ∈ Set.Ioo (0:ℝ) 1) (hw : PositiveScale l w)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun s => origin (p s)) l (𝓝 o))
    (hW : AnalyticAt ℝ W o) (h₁ : W o = 1) (hM : Evaluates l w p W M)
    (hR : BoundedCoeff l R) (hz : Recurs l w v M Z R) :
    ∃ S : Family ℕ X (Both (Col)), BoundedCoeff l S ∧
      (∀ s n x j, branch j (S s n x) = θ^j.natAbs • Z j s n x) ∧
      ∃ Q : Family ℕ X ((Col) →L[ℝ] Both (Col)),
        Evaluates l w p (fun z => (forward X θ (W z)).prod (backward X θ (W z))) Q ∧
        Modulo l w v S (Series.apply Q R) := by
  obtain ⟨k,h⟩ := (priced ht).exists
  obtain ⟨A,B,hA,hB,ha,hb,hf,hg⟩ := hz.2 k h.period
  obtain ⟨J,hJ,hP⟩ := positive h hw hp ho hW h₁ hM hA ha hz.1 hR hf
  obtain ⟨K,hK,hQ⟩ := negative h hw hp ho hW h₁ hM hB hb hz.1 hR hg
  refine ⟨pair (Move.read (scale h) A) (Move.read (scale h) B),
    pair_bound (bounded_linear _ ha) (bounded_linear _ hb),?_,joined J K,
    joined_eval hJ hK hw.zero,pair_modulo hw hP hQ⟩
  exact branch_measured h hA hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
