module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Constant

/-! Ordinary real radial equations give the forward recurrences in the constant chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ
open Constant (Space embed)

namespace Loop

variable {κ : Type} [Fintype κ]
local notation "V" => (κ → ℝ)

/-- The two radial recurrences and the bound above the first magnetic
level at a single law. -/
structure Ordinary (l : Loop Empty κ) (a : ℝ) (w : ℕ → V) (b : V)
    (v : ℕ → ℝ) (q : ℝ) : Prop where
  initial : w 0 = 0
  base : v 0 = l.direct 0 0
  solve : ∀ n : ℕ, l.gram 0 (w (n+1)) = l.source 0 (n+1 : ℕ) +
    ∑ j ∈ Finset.range n, l.step j 0 (w (n-j))
  observe : ∀ n : ℕ, v (n+1) = l.direct 0 (n+1 : ℕ) +
    ∑ j ∈ Finset.range n, l.edge j 0 (w (n-j))
  vector : ∀ i, ∃ C : ℝ, ∀ n, |w n i - a^n * b i| ≤ C
  scalar : ∃ C : ℝ, ∀ n, |v n - a^n * q| ≤ C

theorem Ordinary.forward {l : Loop Empty κ} {a : Space → ℝ} {w : ℕ → V} {b : V}
    {v : ℕ → ℝ} {q : ℝ} (h : l.Ordinary (a 0) w b v q) :
    l.Forward Constant.base 0 a (fun n i => embed (w n i)) (fun i => embed (b i))
      (fun n => embed (v n)) (embed q) := by
  constructor
  · funext i
    rw [h.initial,Pi.zero_apply,map_zero,Pi.zero_apply]
  · rw [h.base,Grid.scalar,Constant.coefficient]
  · intro n
    funext i
    simp only [Pi.add_apply,Finset.sum_apply,Constant.block,Grid.rows,Grid.vector,
      Constant.coefficient,h.solve,map_add,map_sum]
  · intro n
    simp only [Grid.scalar,Constant.coefficient,Constant.form,h.observe,map_add,map_sum]
  · intro i
    simpa only [Constant.coefficient,map_sub,map_mul,map_pow] using
      Constant.weak (x := fun n => w n i - a 0 ^ n * b i) (h.vector i)
  · simpa only [Constant.coefficient,map_sub,map_mul,map_pow] using
      Constant.weak (x := fun n => v n - a 0 ^ n * q) h.scalar

end Loop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
