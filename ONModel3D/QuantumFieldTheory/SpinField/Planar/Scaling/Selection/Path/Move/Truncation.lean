module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log

/-! Re-expand a finite polynomial at a moving point. The target family
need not have a common radius of convergence. The order needed in the
source is chosen only after the tested degree and accuracy are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}

def rebase (p : Family ι X E) (x : ι → X) (m : ℕ) : Family ι X E :=
  fun s k => ((p s).changeOriginSeries k).partialSum (m+1-k) (x s)

def Translates (l : Filter ι) (a : ι → ℝ) (x : ι → X) (p q : Family ι X E) : Prop :=
  Secant.Represents l a q (rebase p x)

theorem rebase_jet (p : Family ι X E) (x y : ι → X) (m : ℕ) (s : ι) :
    jet (rebase p x m) m y s = jet p m (fun i => x i + y i) s :=
  (Secant.triangle (p s) m (x s) (y s)).symm

theorem rebase_bound (hp : BoundedCoeff l p) (hx : Tendsto x l (𝓝 0)) (m : ℕ) :
    BoundedCoeff l (rebase p x m) := by
  intro i
  by_cases hi : i ≤ m
  · rw [show (fun s => rebase p x m s i) = jet (fun s => (p s).changeOriginSeries i)
       (m-i) x by
        funext s
        simp only [rebase, jet, show m+1-i = m-i+1 by omega]]
    exact (bounded_change hp i).jet_le hx _
  simp only [rebase, Nat.sub_eq_zero_of_le (by omega : m+1 ≤ i),
    FormalMultilinearSeries.partialSum, sum_range_zero]
  exact isBigO_zero _ _

theorem rebase_reindex (p : Family ι X E) (x : ι → X) (m : ℕ) (t : κ → ι) :
    rebase p x m ∘ t = rebase (p ∘ t) (x ∘ t) m := rfl

theorem power {E : Type*} [NormedAddCommGroup E] {z : ι → E} {N k : ℕ}
    (hz : z =O[l] a) (ha : Tendsto a l (𝓝 0)) (hk : N ≤ k) :
    (fun s => ‖z s‖ ^ k) =O[l] fun s => a s ^ N := by
  have hv := norm_power ha hk
  simp only [← norm_pow, isBigO_norm_left, isBigO_norm_right] at hv
  exact (hz.norm_left.pow k).trans hv

theorem lower {y : ι → X} {m k N : ℕ} (hp : BoundedCoeff l p)
    (hy : y =O[l] a) (ha : Tendsto a l (𝓝 0)) (hm : k ≤ m) (hk : N ≤ k+1) :
    (fun s => jet p m y s - jet p k y s) =O[l] fun s => a s ^ N :=
  (hp.tail (hy.trans_tendsto ha) hm).trans (power hy ha hk)

theorem rebase_error (hp : BoundedCoeff l p) (hx : Tendsto x l (𝓝 0))
    {i k m : ℕ} (hi : i ≤ k) (hk : k ≤ m) :
    (fun s => rebase p x m s i - rebase p x k s i)
      =O[l] fun s => ‖x s‖ ^ (k+1-i) := by
  simp only [rebase, show m+1-i = m-i+1 by omega, show k+1-i = k-i+1 by omega]
  exact (bounded_change hp i).tail hx (Nat.sub_le_sub_right hk i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
