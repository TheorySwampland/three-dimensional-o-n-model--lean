module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push

/-! Start with the full inner clearance, reduce it when needed, and
insert a new shell. Only the new shell needs a separation estimate
against the old stack. Its cost is added to the existing total. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open QFTInfra.Foundation
open Collision.Ring (Stack Capacity factor shell Gauge Control CapacityAt PlanAt
  shell_dist_at shell_profile_at)

variable {ν : State} {z : UnitFn} {Γ : Gauge} {Δ C M T η H ε : ℝ} {S : Stack}

theorem ReadyAt.empty (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M) (hT : 0 ≤ T) (hη : 0 ≤ η)
    (ht : η*T*Real.exp (8*T) ≤ 1/4) (hH : 0 < H) :
    ReadyAt ν z Γ C M T η H (H/16) Stack.empty := by
  refine ⟨h,hc,hT,?_,?_⟩
  · exact ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j,(Stack.empty_total M).trans_le hT,hη,ht⟩
  · exact ⟨by positivity,by linarith,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩

theorem ReadyAt.shrink (h : ReadyAt ν z Γ C M T η H ε S) {θ : ℝ}
    (ha : 0 < θ) (hb : θ ≤ ε) : ReadyAt ν z Γ C M T η H θ S :=
  ⟨h.control,h.capacity,h.nonneg,h.valid,
    ha,by linarith only [hb,h.centered.small],fun j => hb.trans (h.centered.inner j),
    h.centered.outer,h.centered.zone⟩

private theorem shell_norm {r : ℝ} {e x : Point 2} (he : ‖e‖ = 1) (hr : 0 < r)
    (hx : x ∈ (Γ.shell 0 e r).region) : r/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*r := by
  have hs := shell_dist_at he hr hx
  rw [dist_zero_left] at hs
  constructor <;> linarith only [hs.1,hs.2,hr]

theorem ReadyAt.push (h : ReadyAt ν z Γ C M T η H ε S) {r t : ℝ} {e : Point 2}
    (hC : 256 ≤ C) (he : ‖e‖ = 1) (hr : 0 < r) (hε : 16*r ≤ ε)
    (ho : Γ.rate ε ≤ η * Γ.rate r) (hs : M * |t| ≤ 1/8)
    (ht : M * |t| + S.total M ≤ T) (hc : Γ.Comparable r 16) :
    ReadyAt ν z Γ C M T η H r (S.push r (Γ.shell 0 e r) t) := by
  have hp : PlanAt Γ C M T η S.radius S.zone S.dose := h.valid
  have hsmall : 16*r ≤ H := by linarith only [hε,h.centered.small,hr]
  have hinner (j : Fin S.length) : r ≤ S.radius j := by
    linarith only [hr,hε,h.centered.inner j]
  have hd (j : Fin S.length) (x : Point 2) (hx : x ∈ (Γ.shell 0 e r).region)
      (y : Point 2) (hy : y ∈ (S.zone j).region) : S.radius j / 4 ≤ dist x y := by
    rw [dist_comm,dist_eq_norm]
    linarith only [norm_sub_norm_le y x,(shell_norm he hr hx).2,hε,h.centered.inner j,
      (h.centered.zone j y hy).1,hr]
  refine ⟨h.control,h.capacity,h.nonneg,?_,?_⟩
  · unfold Stack.ValidAt
    refine ⟨?_,?_,?_,?_,(S.push_total r _ t M).trans_le ht,hp.leak,hp.tiny⟩
    · exact Fin.cases (shell_profile_at h.control hC 0 he hr
        (hc.mono (le_trans (by norm_num : (16:ℝ) ≤ 256) hC))) hp.profile
    · intro j k
      cases j using Fin.cases <;> cases k using Fin.cases
      · exact fun hne => (hne rfl).elim
      · exact fun _ => hd _
      · intro _ x hx y hy
        rw [dist_comm]
        exact (div_le_div_of_nonneg_right (hinner _) (by norm_num : (0:ℝ) ≤ 4)).trans
          (hd _ y hy x hx)
      · exact fun hne => hp.apart _ _ (fun heq => hne (congrArg Fin.succ heq))
    · intro j k hjk
      cases k using Fin.cases with
      | zero => exact (Nat.not_lt_zero j.val hjk).elim
      | succ k =>
        cases j using Fin.cases with
        | zero => exact (h.control.anti h.centered.pos (h.centered.inner k)).trans ho
        | succ j => exact hp.order j k (Fin.succ_lt_succ_iff.mp hjk)
    · exact Fin.cases hs hp.small
  · exact ⟨hr,hsmall,Fin.cases le_rfl hinner,Fin.cases hsmall h.centered.outer,
      Fin.cases (fun _ hx => shell_norm he hr hx) h.centered.zone⟩

theorem Ready.empty (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : Capacity ν z Δ C M) (hT : 0 ≤ T) (hη : 0 ≤ η)
    (ht : η*T*Real.exp (8*T) ≤ 1/4) (hH : 0 < H) :
    Ready ν z Δ C M T η H (H/16) Stack.empty :=
  (ReadyAt.empty (h.control hg) hc.general hT hη ht hH).original h hg

theorem Ready.shrink (h : Ready ν z Δ C M T η H ε S) {θ : ℝ}
    (ha : 0 < θ) (hb : θ ≤ ε) : Ready ν z Δ C M T η H θ S :=
  (h.general.shrink ha hb).original h.regular h.grid

theorem Ready.push (h : Ready ν z Δ C M T η H ε S) {r t : ℝ} {e : Point 2}
    (hC : 256 ≤ C) (he : ‖e‖ = 1) (hr : 0 < r) (hε : 16*r ≤ ε)
    (ho : factor Δ ε ≤ η * factor Δ r) (hs : M * |t| ≤ 1/8)
    (ht : M * |t| + S.total M ≤ T) :
    Ready ν z Δ C M T η H r (S.push r (shell Δ 0 e r) t) :=
  (h.general.push hC he hr hε ho hs ht (h.regular.comparable hr)).original h.regular h.grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
