module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Separate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The initial and final annuli have the same center, depth and ambient table. Every exterior support other than the distinguished one misses the final annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (domain size Placed)
open Survey (Index shell thickness extentBox)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m N P j c g d l R : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {i : Index p} {z v : Site}
    {δ σ a e C D : ℝ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem placement (hN : 1 ≤ N) (hc : 1 ≤ c) (hp : 4*N+10 ≤ P)
    (hδ : 0 < δ) (hC : 1 ≤ C) (hg : (g:ℝ) ≤ C) (hD : 1 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ p : List Signal.Mark, Expense.Record K g j p →
    ∀ i : Index p, exp (δ*j) ≤ (p.get i).2.1 →
    ∀ v : Site, 256*C*D*‖v‖ ≤ (p.get i).2.1 →
      let l := small P j v
      let R := large C (p.get i).2.1
      D*(l:ℝ) ≤ R ∧ 0 < R ∧ ((p.get i).2.1:ℝ) ≤ 2*C*R ∧
      R ≤ (p.get i).2.1 ∧ (l:ℝ) ≤ (j:ℝ)^(P+1)*max ‖v‖ 1 ∧
      Placed m N (c*j) l (p.get i).1 ∧ Placed m N (c*j) R (p.get i).1 ∧
      (g:ℝ)*R ≤ (p.get i).2.1 := by
  filter_upwards [gap hδ hC hD P,thick m hc hp,eventually_ge_atTop 128]
    with j hs ht hj p hw i hi v hv
  intro l R
  obtain ⟨hl,hR,hd⟩ := hs _ hi v hv
  have h₁ : l ≤ R := (Nat.cast_le (α := ℝ)).mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) hD).trans hl)
  have h₂ := large_le hC (p.get i).2.1
  have h₃ : width m * (32*thickness 4 ((c*j)^N)) ≤ l :=
    ht.trans ((Nat.pow_le_pow_right (by omega : 0 < j) (Nat.sub_le P 1)).trans
      (small_lower P j v))
  have h₄ := inside hw hc hN i (h₃.trans h₁) h₂
  exact ⟨hl,hR,hd,h₂,small_upper hj v P,inside hw hc hN i h₃ (h₁.trans h₂),h₄,
    outer_le hg (zero_lt_one.trans_le hC) _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
