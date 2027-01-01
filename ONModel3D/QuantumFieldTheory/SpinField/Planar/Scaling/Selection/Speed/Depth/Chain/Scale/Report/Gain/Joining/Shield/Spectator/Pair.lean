module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Guard

/-! Compare every wall simultaneously with the matrix printed in the reference book. The constant matrix inverse is shared across all heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open QFTInfra.Foundation (Point Config radius)
open Critical Filter Network
open Network.Diagram (Shape Data Leg Branch Chain size first)
open Cut (Atom label)
open scoped Topology Classical
variable
    {s : Shape} {x : Data s} {B : ℕ} {A Δ ε : ℝ} {R τ : Spacing} {t : ℕ → ℝ}
open Network.Flow Network.Flow.Mark
variable
  {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {T : ℝ}

open Mark.Book (key)
variable {κ : Type} [Fintype κ] {F : Frame κ}
    {b : Book κ} {D : Module.End ℝ (κ → ℝ)}

def Consequent (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (ρ : Spacing) (x : Data s) (u : ℕ → Multiset (Atom s) → ℝ) : Prop :=
  ∀ {ε : ℝ} {w : Multiset (Atom s)}, 0 ≤ ε → Safe ρ.val ε x w →
    Tendsto (fun j => u j w) atTop
      (𝓝 (L (w.map (Mark.token ℝ ∘ b.labels ρ x)).prod))

variable {u : ℕ → Multiset (Atom s) → ℝ}

theorem matrix_limit (hu : Consequent b L F.ratio x u)
    (i : Chain s) (j : ℕ) (hj : j < s.2.2 i + 1) (k l : κ) :
    Tendsto (fun n => ((b.scheme s).wall i j).matrix (RingHom.id ℝ) (u n) k l)
      atTop (𝓝 (b.matrixAt L F x i j k l)) := by
  obtain ⟨ε,hm⟩ := margin b.inner b.outer
  have hg := hm.gram b.base F.ratio.property b.small x i j hj k l
  simp only [Cut.Wall.matrix,Mark.Book.matrixAt,Matrix.of_apply,Cut.Program.mean]
  exact tendsto_finsetSum _ fun r _ => (hu hm.positive.le (hg r)).const_mul _

theorem key_limit [DecidableEq κ] (hu : Consequent b L F.ratio x u) (he : F.ends = b.ends)
    (hd : ∀ y, gram F L (D y) = y) (hc : Similar L)
    {v : ℕ → Cut.Key s κ → ℝ} (i : Chain s) (j : ℕ) (hj : j < s.2.2 i + 1)
    (h : ∀ᶠ n in atTop, ((b.scheme s).wall i j).matrix (RingHom.id ℝ) (u n) *
      Matrix.of (fun k l => v n (i,j,k,l)) = 1) (k l : κ) :
    Tendsto (fun n => v n (i,j,k,l)) atTop (𝓝 (key D (i,j,k,l))) := by
  refine inverse_limit (m := fun n => ((b.scheme s).wall i j).matrix (RingHom.id ℝ) (u n))
    (r := fun n => Matrix.of (fun k l => v n (i,j,k,l)))
    (Mark.Book.matrix L D F he hd hc x i j) h (matrix_limit hu i j hj) k l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
