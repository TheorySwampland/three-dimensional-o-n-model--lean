module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform separation estimates for filling a cleared sphere or putting a chain around a contained family. -/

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

variable {x y : Item}

def LocalAt (A B : ℝ) (q : Sphere) (x : Item) : Prop :=
  radius (x.center-q.1) + A*x.last B < q.2.val

theorem LocalAt.free (hx : LocalAt A B q x) (hy : Spared A B q y) : Free A B y x := by
  unfold LocalAt at hx
  rcases hy with hy|hy
  · left
    rw [Apart]
    linarith only [hx,hy,triangle y.center x.center q.1]
  right; right
  rw [Within]
  linarith only [hx,hy,triangle x.center q.1 y.center,radius_flip q.1 y.center]

theorem Inside.localAt (hx : Inside A B q x) (hr : Ratio A B) : LocalAt A B q x :=
  hx.trans_le (div_le_self q.2.property.le hr.one)

theorem LocalAt.first (h : LocalAt A B q x) (hr : Ratio A B) :
    x.first < q.2.val :=
  ((x.first_le hr.large.le).trans (le_mul_of_one_le_left
    (x.last_pos hr.large.le).le hr.one)).trans_lt
      (lt_of_le_of_lt (le_add_of_nonneg_left (radial_pos x.center q.1)) h)

theorem LocalAt.center (h : LocalAt A B q x) (hr : Ratio A B) :
    radius (x.center-q.1) < q.2.val :=
  lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_pos hr.pos (x.last_pos hr.large.le)).le) h

theorem power_top (hq : ∃ p : ℤ, q.2.val = F.period^p) (n : ℕ) :
    ∃ p : ℤ, (top F.ratio q n).2.val = F.period^p := by
  rw [top_val]
  exact power_mul hq (power_ratio F n)

theorem power_bottom (hq : ∃ p : ℤ, q.2.val = F.period^p) (n : ℕ) :
    ∃ p : ℤ, (bottom F.ratio q n).2.val = F.period^p := by
  rw [bottom_val,← Slot.scale_val]
  exact power_mul ⟨_,Slot.scale_lattice F n⟩ hq

theorem proper_ring (hq : ∃ p : ℤ, q.2.val = F.period^p) (n : ℕ) :
    Proper F (ring q n) := by
  refine ⟨legal_ring _ _ _ _,?_⟩
  obtain ⟨p,hp⟩ := hq
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact fun _ => Slot.tuned_of_power F hp

theorem ring_local (hr : Ratio A B) (hl : Line B n q s) (i : Fin (ring q n).1) :
    LocalAt A B s ((ring q n).2 i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change radius (q.1-s.1) + A * (q.2.val * B^n) < s.2.val
    rw [hl.center,radial_zero,zero_add,hl.radius,pow_succ,← mul_assoc q.2.val,mul_comm A]
    exact mul_lt_mul_of_pos_left ((show A ≤ A^2 by nlinarith only [hr.one]).trans_lt hr.ratio)
      (mul_pos q.2.property (pow_pos hr.base _))

theorem ring_inside (hx : Inside A B q x) (n : ℕ) (i : Fin (ring q n).1) :
    Free A B x ((ring q n).2 i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact Or.inr (Or.inl hx)

theorem ClearAt.attach (h : ClearAt F w q) (hv : Proper F v)
    (hh : ∀ i, LocalAt F.protect F.ratio.val q (v.2 i)) :
    Proper F (join w v) :=
  ⟨Legal.join h.legal hv.legal (fun i j => (hh j).free (h.clear i)),
    Slot.tuned_join F h.tuned hv.tuned⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
