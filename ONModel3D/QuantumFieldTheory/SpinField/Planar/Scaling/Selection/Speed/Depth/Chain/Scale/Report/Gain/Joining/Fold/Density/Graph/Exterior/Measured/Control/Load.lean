module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At any fixed table width the price of adding an outer template retains the exponential gain. The empty word has unit cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}


theorem geometric (F : Frame κ) (n : ℕ) : exp (log 2*n) ≤ |F.puff n| := by
  rw [mul_comm,Real.exp_natCast_mul,Real.exp_log two_pos,Frame.puff]
  exact (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^n)
    (one_le_pow₀ F.ratio_ge)).trans (le_abs_self _)

private def item (F : Frame κ) (w : Flow.Family) : Weight Unit :=
  F.diagram.pull (fun _ => w) measurable_const

local notation "P" => Flow.load F.ratio.val F.cost

theorem charged (u : Wide) {v : Flow.Family} {K : ℝ}
    (h : Room.Charge F K (F.puff n) v w) :
    exp (log 2*n) * P u.val v ≤ K * P u.val w := by
  have hb : Weight.Pays (item F v) (item F w) (fun _ => F.puff n) K () := h
  exact (mul_le_mul_of_nonneg_right (geometric F n)
    (Flow.load_pos F.ratio.property F.cost_pos u.val v).le).trans (hb.level u)

theorem vacant (u : Wide) {K : ℝ}
    (h : Room.UnitCharge F K (F.puff n) w) :
    exp (log 2*n) * P u.val w ≤ K := by
  have hb : Weight.Pays (item F w) Weight.one (fun _ => F.puff n) K () := h
  have he := hb.level u
  rw [Weight.one_level,mul_one] at he
  exact (mul_le_mul_of_nonneg_right (geometric F n)
    (Flow.load_pos F.ratio.property F.cost_pos u.val w).le).trans he

theorem loads {N : Tuning κ} (u : Wide)
    (hf : Fit F) (ha : Room.Ample F N F.bound)
    (w : Flow.Family) (q : Sphere) (i : Fin F.ends.count) (n : ℕ) :
    exp (log 2*n) * P u.val (join w (F.crown i ((w,q),n))) ≤
      F.bound * P u.val (pad w q) ∧
    exp (log 2*n) * P u.val (F.crown i ((w,q),n)) ≤ F.bound :=
  ⟨charged u (ha.crown_price hf w q i n),vacant u (ha.vacant_price hf w q i n)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
