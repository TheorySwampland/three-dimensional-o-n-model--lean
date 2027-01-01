module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Edit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Prepare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass from geometric cost bounds to the two charges. Refining legs preserves the period lattice and consumes at most the grid allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

theorem charge (h : Bill.Paid F.ratio.val F.cost K c (bill F.ratio.val v) (bill F.ratio.val w)) :
    Charge F K c v w := h

theorem pairCharge (h : Bill.Paid F.ratio.val F.cost K c
    (bill F.ratio.val u + bill F.ratio.val v) (bill F.ratio.val w)) :
    PairCharge F K c u v w := by
  rw [Bill.Paid,Bill.amp_add] at h
  exact h

theorem power_mul {x y : ℝ} (hx : ∃ p : ℤ, x = F.period^p)
    (hy : ∃ p : ℤ, y = F.period^p) : ∃ p : ℤ, x*y = F.period^p := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨p+q,by rw [zpow_add₀ F.period_pos.ne',hp,hq]⟩

theorem finer_power (F : Frame κ) (m : ℕ) :
    ∃ p : ℤ, (F.finer m).val = F.period^p :=
  ⟨-(m:ℤ),by rw [zpow_neg,zpow_natCast]; rfl⟩

theorem tuned_yield (hw : F.Tuned w) (q : Sphere) (m : ℕ) :
    F.Tuned (each (Flow.yield F.protect (F.finer m)) q w) := by
  intro i
  suffices ∃ p : ℤ, (Flow.yield F.protect (F.finer m) q (w.2 i)).first = F.period^p by
    obtain ⟨p,hp⟩ := this
    exact Slot.tuned_of_power F hp
  have hi : ∃ p : ℤ, (w.2 i).first = F.period^p := ⟨_,(hw i).symm⟩
  rw [Flow.yield]
  split
  · generalize w.2 i = x at hi ⊢
    rcases x with x|x
    · exact power_mul (finer_power F m) hi
    exact hi
  exact hi

theorem Ample.refine (h : Ample F N K) (hf : Fit F)
    (he : Entry F.protect F.ratio.val q (F.finer N.finer) w) :
    Charge F K ((F.finer N.finer).val⁻¹^(touching F.protect (w,q)-1))
      (pad (each (Flow.yield F.protect (F.finer N.finer)) q w) q) (pad w q) := by
  obtain ⟨S,hg,hs⟩ := h.margins.grid
  have hc : touching F.protect (w,q) ≤ N.depth := (he.count hg (of_fit hf)).trans_eq hs.symm
  have ht := (F.finer N.finer).property
  have hu : 1 ≤ (F.finer N.finer).val⁻¹ := one_le_inv₀ ht |>.mpr he.small
  have hv : |(F.finer N.finer).val⁻¹^(touching F.protect (w,q)-1)| ≤
      (F.finer N.finer).val⁻¹^N.depth := by
    rw [abs_of_pos (pow_pos (inv_pos.mpr ht) _)]
    exact pow_le_pow_right₀ hu ((Nat.sub_le _ _).trans hc)
  let T := selected (Touches F.protect) q w
  have hz (i : Fin w.1) (hi : i ∈ T) : (w.2 i).marks = 0 :=
    (show (q,w.2 i) ∈ Touches F.protect from (Finset.mem_filter.mp hi).2).1
  have hpos : 0 ≤ 1 + fee F.ratio.val 1 1 (F.finer N.finer).val⁻¹ := by
    have ha := Real.log_nonneg hu
    have hb := Real.log_nonneg (show (1:ℝ) ≤ 1+2*1 by norm_num)
    have hg := gapRate_pos F.ratio.val
    have hm := unitVolume_pos
    unfold fee
    positivity
  have hd := mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ N.depth from
    Nat.cast_le.mpr hc) hpos
  have hp := (edit_loss F.ratio_ge he.small q T hz).mono le_rfl le_rfl hd
  rw [edit_all]
  exact charge ((hp.fixed F.ratio_ge F.cost_pos hv).mono
    F.ratio.property F.cost_pos h.bounds.refinePrice)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
