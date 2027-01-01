module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive

/-! A change of physical base acts on the input variable of each
column. The order of multiplication is reversed by precomposition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

variable {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {u : Family ℕ X X}
    {U : Family ℕ X (Flow.Column X K)} {U₀ : (Flow.Column X K)} {V : Family ℕ X (Flow.Seq (Flow.Column X K))}
    {A : Family ℕ X (X →L[ℝ] X)} {M : Family ℕ X ((Flow.Seq (Flow.Column X K)) →L[ℝ] (Flow.Seq (Flow.Column X K)))}
    {P : Family ℕ X (Flow.Seq (X →L[ℝ] X))}

def step (A : Family ℕ X W) : Family ℕ X (Y →L[ℝ] Y) :=
  Move.read right (Series.identity ℕ X X + A)

def turns (A : Family ℕ X W) : ℕ → Family ℕ X (Y →L[ℝ] Y)
  | 0 => Series.identity ℕ X Y
  | j+1 => step A ⋄ turns A j

def matrix (k : ℕ) (A : Family ℕ X W) : Family ℕ X (Y →L[ℝ] Y) :=
  turns A k - Move.fixed X delay

theorem right_comp (B D : W) :
    (right (K := K) D).comp (right B) = right (B*D) := by
  ext1 v
  ext1 n
  rfl

theorem eval_step (hA : BoundedCoeff l A) :
    Evaluates l w A (fun z : W => right (K := K) (1+z)) (step A) :=
  eval_map (right (X := X) (K := K))
    ((Evaluates.constant (a := w) (p := A) (1:W)).add (Evaluates.self hA))

theorem eval_turns (hA : BoundedCoeff l A) (hw : Tendsto w l (𝓝 0)) (j : ℕ) :
    Evaluates l w A (fun z : W => right (K := K) ((1+z)^j)) (turns A j) := by
  induction j with
  | zero =>
    simp only [turns,pow_zero,right_one]
    exact Evaluates.constant (ContinuousLinearMap.id ℝ Y)
  | succ j ih =>
    simp only [turns,pow_succ,← right_comp]
    exact (eval_step hA).compose ih hw

theorem eval_matrix (hA : BoundedCoeff l A) (hw : Tendsto w l (𝓝 0)) (j : ℕ) :
    Evaluates l w A (equation (K := K) j) (matrix j A) :=
  eval_sub (eval_turns hA hw j) (Evaluates.constant delay)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
