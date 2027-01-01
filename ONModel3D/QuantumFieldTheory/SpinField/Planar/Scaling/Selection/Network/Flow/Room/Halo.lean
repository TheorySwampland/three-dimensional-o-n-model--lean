module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Contact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On each shell the same light bound suffices, independently of the length of the contact chain. -/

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
variable {x y : Point 2}

variable {d₀ : Fin 2}

theorem leaf_scale (F : Frame κ) (N : Tuning κ) (s : Sphere) :
    s.2.val / extent F N ≤ (F.finer N.soft).val * s.2.val := by
  change s.2.val / extent F N ≤ (F.period^N.soft)⁻¹ * s.2.val
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos F.period_pos _) ?_) s.2.property.le
  exact (le_mul_of_one_le_left (pow_pos F.period_pos _).le
    (show (1:ℝ) ≤ 4 by norm_num)).trans (extent_soft _ _)

theorem Contact.lower (h : Contact F N q s y) (hf : Fit F)
    (hc : ClearAt F w q) (n : ℕ) (d₀ : Fin 2) :
    Lower (s.2.val/extent F N) y (join w (join (ring s n) (leafAt F N s d₀))) := by
  refine Lower.join (fun i => (div_le_div_of_nonneg_left s.2.property.le zero_lt_two
    (extent_two F N)).trans (h.old hf hc i).1) (Lower.join ?_ (fun _ =>
      le_max_of_le_right (leaf_scale F N s)))
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact fun _ => le_max_of_le_right (div_le_self s.2.property.le (extent_one F N))

theorem Contact.upper (h : Contact F N q s y) (w : Family) (n : ℕ) (d₀ : Fin 2) :
    clearance (join w (join (ring s n) (leafAt F N s d₀))) y ≤
      extent F N * breadth F.ratio.val (join w (join (ring s n) (leafAt F N s d₀))).2 := by
  let v := join w (join (ring s n) (leafAt F N s d₀))
  let i : Fin v.1 := Fin.natAdd w.1 (Fin.natAdd (ring s n).1 (⟨0,Nat.one_pos⟩ : Fin (leafAt F N s d₀).1))
  have he : v.2 i = (leafAt F N s d₀).2 (⟨0,Nat.one_pos⟩ : Fin (leafAt F N s d₀).1) := by
    simp only [v,i,join,Fin.append_right]
  have hl := last_le_breadth F.ratio.val v.2 i
  rw [he] at hl
  have hd : s.2.val ≤ extent F N * breadth F.ratio.val v.2 := by
    rw [mul_comm]
    exact (div_le_iff₀ (extent_pos F N)).mp ((leaf_scale F N s).trans hl)
  have hu := clearance_le y i
  rw [he] at hu
  refine hu.trans (max_le ?_ ?_)
  · change radius (y-s.1) ≤ _
    rw [h.center]
    exact (h.near.le.trans (div_le_self s.2.property.le one_le_two)).trans hd
  exact hl.trans (le_mul_of_one_le_left (breadth_nonneg _ _) (extent_one _ _))

theorem Ample.halo (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hc : ClearAt F w q) (d₀ : Fin 2) (n : ℕ) :
    let v := F.husk N ((w,q,d₀),n)
    Region F N K v v {y | (((w,q,d₀),n),y) ∈ F.shells N} 1 := by
  intro v
  have hv : Proper F v := h.margins.husk_proper hf hc d₀ n
  refine ⟨hv,fun y hy => h.around hf hp hv ?_,fun hn y hy => h.spot hn ?_,
    fun hn => h.ball hn (x := q.1) (bottom F.ratio q n).2.property ?_ ?_⟩
  · unfold v
    rw [h.margins.husk_eq]
    exact (h.margins.contact hf hy).avoids hf hc n d₀
  · unfold v
    rw [h.margins.husk_eq]
    exact (h.margins.contact hf hy).upper w n d₀
  · intro y hy
    have ht := (h.margins.contact hf hy).near
    have hs := (bottom F.ratio q n).2.property.le
    exact ht.trans_le ((div_le_self hs one_le_two).trans (le_mul_of_one_le_left hs (extent_one _ _)))
  intro y hy
  apply Lower.bound _ hn
  unfold v
  rw [h.margins.husk_eq]
  exact (h.margins.contact hf hy).lower hf hc n d₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
