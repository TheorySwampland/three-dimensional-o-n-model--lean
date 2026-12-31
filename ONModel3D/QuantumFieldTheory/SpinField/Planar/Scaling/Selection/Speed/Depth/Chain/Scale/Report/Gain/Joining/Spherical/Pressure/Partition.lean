module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Tower
import Mathlib.Tactic.Linarith

/-! Use the exact scale identity at each state actually visited,
including the scalar partition of the final level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

namespace Tower

variable (w : Tower V m r C L)

theorem product (x : ∀ i, V i) (hx : ∀ i < m, x (i+1) = w.T i (x i))
    (hs : ∀ i ≤ m, ‖x i‖ ≤ r+r) :
    w.Z 0 (x 0) = partition m w.count w.P x := by
  let f (i : ℕ) := exp (w.count i * w.P i (x i))
  have hi (i : ℕ) (h : i ≤ m) :
      w.Z 0 (x 0) = (∏ l ∈ range i, f l) * w.Z i (x i) := by
    induction i with
    | zero => rw [prod_range_zero,one_mul]
    | succ i ih =>
      rw [ih (Nat.le_of_succ_le h), w.factor i h _ (hs i (Nat.le_of_succ_le h)), prod_range_succ, hx i h,mul_assoc]
  rw [hi m le_rfl,w.last _ (hs m le_rfl),partition,prod_range_succ]

variable {s : ∀ j, State (V j)}

theorem sizes (ht : Trajectory s w.sign m r C L H u ρ ε)
    (hb : Bounds r C L H u ρ ε) (hj : j ≤ m) :
    ‖(s j).X‖ ≤ r+r ∧ ‖(s j).B‖ ≤ r+r ∧ ‖(s j).Y‖ ≤ r+r := by
  have hs := ht.control j hj
  obtain ⟨hr,_,he⟩ := hb.small_at m j
  obtain ⟨hx,hy⟩ := hs.size (pow_le_one₀ hb.decay hb.bounded)
    ((ht.quadratic hb hj).trans he)
  have hp := (norm_nonneg _).trans hs.base
  exact ⟨(norm_le_norm_sub_add _ (s j).B).trans (add_le_add (hx.trans hr) hs.base),
    hs.base.trans (le_add_of_nonneg_right hp),(hy.trans hr).trans (le_add_of_nonneg_right hp)⟩

def enlarge {C' : ℝ} (hc : C ≤ C') : Tower V m r C' L :=
  { w with
    regular := fun j hj => Target.increase (w.regular j hj) hc
    scalar := fun j hj x hx => by
      obtain ⟨D,hD⟩ := w.scalar j hj x hx
      exact ⟨D,⟨Target.increase hD.regular hc,hD.normalized,hD.linear,hD.base,hD.zero⟩⟩ }

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
