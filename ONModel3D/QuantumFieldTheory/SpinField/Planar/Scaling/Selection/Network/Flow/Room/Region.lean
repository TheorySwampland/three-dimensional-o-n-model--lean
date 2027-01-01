module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Housing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All data for a density reading over one region. The empty family is evaluated by cancellation before integrating the scalar kernel. -/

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

structure Region (F : Frame κ) (N : Tuning κ) (K : ℝ) (w v : Family)
    (S : Set (Point 2)) (a : ℝ) : Prop where
  proper : Proper F w
  sound : ∀ y ∈ S, SoundAt F N K (w,F.around N.fine w y)
  price : w.1 ≠ 0 → ∀ y ∈ S, Charge F K 1 (pad w (F.around N.fine w y)) v
  mass : w.1 ≠ 0 → MassAt F N K w S a

theorem Spacious.bulk (h : Spacious F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hc : Housed F N w q) :
    Region F N K w w {y | ((w,q),y) ∈ F.bulkSet N} (expense F.ratio.val w.2) :=
  ⟨hc.proper,fun _ hy => h.ample.bulk_sound hf hp hc.proper hy,
    fun hw _ hy => h.bulk_price hf hw hc hy,fun hw => h.bulk_mass hf hw hc⟩

theorem avoid_join (hw : Avoids F N w y) (hv : Avoids F N v y) : Avoids F N (join w v) y := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [join,Fin.append_left] using hw i
  | right i => simpa only [join,Fin.append_right] using hv i

theorem avoid_ring (F : Frame κ) (N : Tuning κ) (s : Sphere) (n : ℕ) (y : Point 2) :
    Avoids F N (ring s n) y := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact fun _ hi => False.elim (Nat.succ_ne_zero _ hi)

def Lower (r : ℝ) (y : Point 2) (w : Family) : Prop :=
  ∀ i, r ≤ max (radius (y-(w.2 i).center)) (w.2 i).first

theorem Lower.join (hw : Lower r y w) (hv : Lower r y v) : Lower r y (Flow.join w v) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Flow.join,Fin.append_left] using hw i
  | right i => simpa only [Flow.join,Fin.append_right] using hv i

theorem Lower.bound (h : Lower (r / extent F N) y w) (hw : w.1 ≠ 0) :
    r ≤ extent F N * clearance w y := by
  rw [mul_comm]
  exact (div_le_iff₀ (extent_pos F N)).mp (clearance_ge hw h)

theorem Margins.hollow_two (h : Margins F N) (hf : Fit F) :
    2 ≤ F.period^N.hollow := by linarith only [h.shell,hf.one]

theorem Margins.hollow_one (h : Margins F N) (hf : Fit F) :
    1 ≤ F.period^N.hollow := one_le_two.trans (h.hollow_two hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
