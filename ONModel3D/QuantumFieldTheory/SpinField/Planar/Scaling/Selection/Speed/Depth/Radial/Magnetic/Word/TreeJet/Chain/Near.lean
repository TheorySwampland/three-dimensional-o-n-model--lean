module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Trial.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Work at a larger test radius when necessary to absorb coefficient extraction in the small absolute errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}

theorem test_mono {α γ : ℝ} (h : γ ≤ α) (k j : ℕ) (v : Direction) :
    testNorm k (Arm.test α k j) v ≤ testNorm k (Arm.test γ k j) v := by
  have ht : Arm.test α k j ≤ Arm.test γ k j := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right h (by positivity)))
      (Nat.cast_nonneg _))
  rw [testNorm,radius_eq,testNorm,radius_eq,abs_of_pos (show 0 < Arm.test α k j from exp_pos _),
    abs_of_pos (show 0 < Arm.test γ k j from exp_pos _)]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le ht i) (apply_nonneg ..)

theorem Control.raise {w p : ℕ → ℝ} (h : Control q M ε η z n w p)
    (hh : η ≤ H) : Control q M ε H z n w p :=
  ⟨h.local_pos,h.predicted_pos,h.local_first.trans (add_le_add le_rfl hh),
    h.predicted_first.trans (add_le_add le_rfl hh),fun i hi =>
      (h.local_next i hi).trans (add_le_add le_rfl hh),fun i hi =>
      (h.predicted_next i hi).trans (add_le_add le_rfl hh)⟩

theorem Prices.raise {w p : Branch s → ℕ → ℝ} {z' : ℝ}
    (h : Prices A B x a L M ε η z w p)
    (hh : η ≤ H) (hz : z' ≤ z) : Prices A B x a L M ε H z' w p :=
  ⟨fun i => (h.branch i).raise hh,hz.trans (h.root.trans (add_le_add le_rfl hh))⟩

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {α γ : ℝ} {v u : Direction}

theorem near (ha : 0 < γ) (hg : γ ≤ α) (hc : γ ≤ c)
    (hv : testNorm k (Arm.test γ k j) (v-u) ≤ loss H (2*c) (F.size t) j)
    (w p : Branch (Contact.form t) → ℕ → ℝ)
    (h : Prices F.protect F.ratio.val (Tree.drawing t.val.val) a L M ε
      (loss H (2*c) (F.size t) j) (testNorm k (Arm.test γ k j) u) w p) :
    Approximation F a L M ε k j t α (loss H c (F.size t) j) v := by
  have hj := Nat.cast_nonneg (α := ℝ) j
  have he := mul_le_mul_of_nonneg_right hc hj
  have ht := mul_nonneg ha.le hj
  refine ⟨u,?_,w,p,h.raise (exp_le_exp.mpr (by linarith only [he,ht]))
    (test_mono hg _ _ _)⟩
  rw [← map_sub]
  refine (Arm.extract _ ha _ _).trans ((mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans ?_)
  rw [loss,loss,← exp_add,exp_le_exp]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
