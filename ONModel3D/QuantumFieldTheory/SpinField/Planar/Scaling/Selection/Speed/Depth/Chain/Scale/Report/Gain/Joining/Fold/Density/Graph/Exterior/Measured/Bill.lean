module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Price
import Mathlib.Tactic.Positivity

/-! Estimate the cut tail against any exponentially decaying exterior column. The bound is uniform in the shell centers and keeps the actual dual matrix at each shifted sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Filter Real WordJet Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open scoped Matrix Classical Topology

variable {κ : Type} [Fintype κ] {δ A C D : ℝ} {j n T k : ℕ}


variable {F : Frame κ} {b : Book κ} {G : Sphere → Matrix κ κ Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction} {g : Sphere}

def Bounded (F : Frame κ) (b : Book κ) (G : Sphere → Matrix κ κ Direction)
    (U : Sphere → Space Direction →ₗ[Direction] Direction)
    (g : Sphere) (T k : ℕ) (δ A D : ℝ) : Prop :=
  (∀ n < T, ∀ i, testNorm k 1 (shell F b U g n i) ≤ exp (A-δ*n)) ∧
    ∀ i h, testNorm k 1 (G g i h) ≤ exp D

def Falls (k T : ℕ) (C δ : ℝ) (f : ℕ → κ → Direction) : Prop :=
  ∀ j < T, ∀ i, testNorm k 1 (f j i) ≤ exp (C-δ*j)

set_option maxHeartbeats 1200000 in
theorem bill (hδ : 0 < δ) (h : Affordable κ δ T)
    {q : ℕ → Sphere} {f : ℕ → κ → Direction}
    (hb : ∀ j < T, Bounded F b G U (q j) T k δ A D)
    (hf : Falls k T C δ f) :
    testNorm k 1 (∑ j ∈ range T, lost F b G U (q j) T j ⬝ᵥ f j) ≤
      exp (A+D+C-δ/2*T) := by
  simp only [lost_sum,dotProduct,Finset.sum_apply,Matrix.vecMul,Finset.sum_mul]
  refine le_trans ?_ (price h A D C)
  refine count (by positivity) (card_range T).le ?_
  intro j hj
  have h₁ := mem_range.mp hj
  refine count (by positivity) (card_univ (α := κ)).le ?_
  intro i _
  refine count (by positivity) (by rw [Nat.card_Ico]; exact Nat.sub_le _ _) ?_
  intro n hn
  refine count (by positivity) (card_univ (α := κ)).le ?_
  intro u _
  exact omitted hδ hn ((hb j h₁).1 n (mem_Ico.mp hn).2 u) ((hb j h₁).2 u i) (hf j h₁ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
