module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Run
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Only the prefix of the first variation needs two boundary
conditions. Later layers use the unweighted forward recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

open Reference.Intermediate (stop)
variable {a : Schedule} {s : ∀ j, State (V j)}

structure Prefix (a : Schedule) where
  k : ℕ
  C : ℝ
  M : ℝ
  A : ℝ
  positive : 0 < k
  radius : 0 < a.r
  amplitude : 0 < a.ε
  growth : 1 ≤ A
  tangent : a.u a.d₀ * a.L ≤ A
  term : a.u a.d₀ * C^3 ≤ A
  shrink : 2*A*a.ρ^k ≤ a.ρ
  regular : C ≤ a.C
  initial : M ≤ a.C
  response : A ≤ a.C
  target : Bounds a.r C a.L M (a.u a.d₀) a.ρ a.ε

namespace Prefix

variable (p : Prefix a)

def low (p : Prefix a) : Schedule :=
  { a with C := p.C, H := p.M, bounds := p.target }

theorem tune (w : Tower V m a.r p.C a.L) (hd : a.d₀ ≤ d)
    (hs : w.Runs s) (hi : ‖(s 0).error‖ ≤ a.H * size a.ε (a.u d) m 0 ^ 2)
    (hg : (s 0).Parity (w.sign 0))
    (h₀ : ‖(s 0).Y-(s 0).y‖ ≤ p.M * size a.ε (a.u d) m 0 ^ 2)
    (hb : ∀ i ≤ m, ‖(s i).B‖ ≤ a.r ∧ p.C*‖(s i).B‖ ≤ 1 ∧
      ‖(s i).B‖ ≤ p.C * (a.ρ^2)^i)
    (hy : ∀ i ≤ m, ‖(s i).y‖ ≤ (p.C-1) * size a.ε (a.u d) m i)
    (hp : ∀ i ≤ stop p.k m,
      ‖(s i).v - (s i).y‖ ≤ p.A * size a.ε (a.u d) m i * (a.ρ^2)^i) :
    Trajectory s w.sign m a.r a.C a.L a.H (a.u d) a.ρ a.ε := by
  have hu : 0 < a.u d := rpow_pos_of_pos (zero_lt_one.trans a.scale) _
  have hm : a.u d ≤ a.u a.d₀ := rpow_le_rpow_of_exponent_le a.scale.le (neg_le_neg hd)
  have he := w.evolution p.radius hs fun i h => ⟨(hb i h).1,(hb i h).2.1⟩
  exact he.trajectory (p.low.estimates hd) p.amplitude hu p.growth
    ((mul_le_mul_of_nonneg_right hm a.bounds.linear).trans p.tangent)
    ((mul_le_mul_of_nonneg_right hm (pow_nonneg p.target.regular 3)).trans p.term)
    p.shrink p.regular p.initial p.response hi hg h₀
    (fun i h => ⟨(hb i h).1,(hb i h).2.2⟩) hy hp

end Prefix

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
