module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Restriction
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph

/-!
# Sliding a phase sheet and locking one slice of the period
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Gap.Screen.Flow

namespace Flux

variable {L : ℕ} [NeZero L] {B H : Type} [Fintype B] [Fintype H]


def charge (L : ℕ) (u v : H → B) : Edge L B H → XY.Charge (Vertex L B) :=
  Twist.edgeCharge (start u) (stop v)

def wall (L : ℕ) (B : Type) [Fintype B] [NeZero L] : Finset (Vertex L B) :=
  Finset.univ.filter fun p => p.1 = 0

def cutCharge (L : ℕ) [NeZero L] (u v : H → B) [DecidableEq B]
    (e : Edge L B H) : XY.Charge (Vertex L B) :=
  Twist.cut (wall L B) (charge L u v e)

def sheet (t : Time L) (e : Edge L B H) : ℝ :=
  Sum.elim (fun _ => if e.1 = t then 1 else 0) (fun _ => 0) e.2

theorem equivalent_of_change {I E : Type} [Fintype I] [Fintype E]
    {q : E → XY.Charge I} {J d b : E → ℝ}
    (h : ∀ s, ∃ a : I → Circle, ∀ e, turn d s e = q e a * turn b s e) :
    Equivalent q J d b := by
  intro v s
  obtain ⟨a,ha⟩ := h s
  have he : turn d s * v = fun e => q e a * (turn b s * v) e := by
    funext e
    rw [Pi.mul_apply, ha, mul_assoc, Pi.mul_apply]
  rw [he, Twist.partition_shift]

theorem adjacent (u v : H → B) (β : ℝ) (t : Time L) :
    Equivalent (charge L u v) (fun _ => β) (sheet (t+1)) (sheet t) := by
  refine equivalent_of_change fun s =>
    ⟨fun p => if p.1 = t+1 then Circle.exp s else 1, ?_⟩
  rintro ⟨k,z|z⟩
  · have hp (a b : Prop) [Decidable a] [Decidable b] :
        Circle.exp (s * if a then 1 else 0) =
          (if a then Circle.exp s else 1) / (if b then Circle.exp s else 1) *
            Circle.exp (s * if b then 1 else 0) := by
      by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb,div_eq_mul_inv]
    simp only [turn, sheet, Sum.elim_inl, charge, Twist.edgeCharge_apply, start, stop, add_left_inj]
    exact hp _ _
  · simp [turn, sheet, charge, Twist.edgeCharge_apply, start, stop, div_eq_mul_inv]
    exact (mul_inv_cancel _).symm

theorem travel (u v : H → B) (β : ℝ) (t : Time L) :
    Equivalent (charge L u v) (fun _ => β) (sheet t) (sheet 0) := by
  have hi (n : ℕ) :
      Equivalent (charge L u v) (fun _ => β) (sheet (n:Time L)) (sheet 0) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact fun _ _ => rfl
    | succ n ih =>
      rw [Nat.cast_succ]
      exact fun a s => (adjacent u v β n a s).trans (ih a s)
  simpa only [ZMod.natCast_zmod_val] using hi t.val

theorem seam (u v : H → B) (β : ℝ) [DecidableEq B] :
    Equivalent (cutCharge L u v) (fun _ => β) (sheet (-1)) (sheet 0) := by
  refine equivalent_of_change fun s => ⟨fun _ => Circle.exp s, ?_⟩
  rintro ⟨k,z|z⟩
  · have he : k+1 = 0 ↔ k = -1 := add_eq_zero_iff_eq_neg
    have hp (a b : Prop) [Decidable a] [Decidable b] :
        Circle.exp (s * if a then 1 else 0) =
          (if b then 1 else Circle.exp s) / (if a then 1 else Circle.exp s) *
            Circle.exp (s * if b then 1 else 0) := by
      by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb,div_eq_mul_inv]
    simp only [turn, sheet, Sum.elim_inl, cutCharge, Twist.cut_apply, charge,
      Twist.edgeCharge_apply, start, stop, Twist.fixAngles, wall, Finset.mem_filter,
      Finset.mem_univ, true_and, he, Pi.one_apply]
    exact hp _ _
  · simp [turn, sheet, cutCharge, Twist.cut_apply, charge, Twist.edgeCharge_apply,
      start, stop, Twist.fixAngles, wall]

def band (t : Time L) : Edge L B H → ℝ := sheet (t-1) + sheet t

theorem band_travel (u v : H → B) (β : ℝ) (t : Time L) :
    Equivalent (charge L u v) (fun _ => β) (band t) (sheet 0 + sheet 0) :=
  (travel u v β (t-1)).add (travel u v β t)

omit [Fintype B] [Fintype H] [NeZero L] in
theorem disjoint (hL : 2 ≤ L) (e : Edge L B H) :
    band (0:Time L) e * band (L:Time L) e = 0 := by
  rcases e with ⟨k,z|z⟩
  · have hm : ((L:Time L) - 1).val = L - 1 := by
      rw [← Nat.cast_one (R := Time L), ← Nat.cast_sub (by omega),
        ZMod.val_natCast_of_lt (by omega)]
    have ht : (L:Time L).val = L := ZMod.val_natCast_of_lt (by omega)
    have h₁ : (L:Time L) ≠ 0 := fun h => by rw [h, ZMod.val_zero] at ht; omega
    have h₂ : (L:Time L) - 1 ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hm; omega
    have h₃ : (L:Time L) ≠ -1 := by
      intro h
      have he : ((L+1:ℕ) : Time L) = 0 := by rw [Nat.cast_add, Nat.cast_one, h, neg_add_cancel]
      have hh : ((L+1:ℕ) : Time L).val = L+1 := ZMod.val_natCast_of_lt (by omega)
      rw [he, ZMod.val_zero] at hh
      omega
    have h₄ : (L:Time L) - 1 ≠ -1 := fun h => h₁ (by simpa using sub_eq_iff_eq_add.mp h)
    simp only [band, Pi.add_apply, sheet, Sum.elim_inl, zero_sub]
    grind
  · simp [band, sheet]

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Gap.Screen.Flow

namespace Flux

variable {L : ℕ} [NeZero L] {B H : Type} [Fintype B] [Fintype H]


theorem sheet_value (q : Edge L B H → XY.Charge (Vertex L B))
    (β : ℝ) (t : Time L) (σ : SpinTable L B) :
    Flow.slope q (fun _ => β) (sheet t) 1 σ =
      ∑ z : B, -β * XY.im (q (t, Sum.inl z) σ) := by
  simp only [Flow.slope, Fintype.sum_prod_type, Fintype.sum_sum_type, Pi.one_apply, mul_one,
    sheet, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single t]
  · simp [mul_neg, neg_mul]
  · intro k _ hk
    simp [hk]
  · simp

theorem band_value (u v : H → B) (β : ℝ) (t : Time L) (σ : SpinTable L B) :
    Flow.slope (charge L u v) (fun _ => β) (band t) 1 σ = V β t 1 σ := by
  rw [band, slope_add, sheet_value, sheet_value]
  simp only [V, D, Pi.one_apply, one_mul, Finset.sum_add_distrib]
  rfl

theorem diameter (hL : 2 ≤ L) (u v : H → B) (β : ℝ) :
    K u v β (L:Time L) 1 1 =
      4*curvature (charge L u v) (fun _ => β) (sheet (0:Time L)) := by
  have he : Equivalent (charge L u v) (fun _ => β) (band 0) (band L) := by
    intro w t
    exact (band_travel u v β 0 w t).trans (band_travel u v β L w t).symm
  have hm := cross he (disjoint hL)
  rw [(band_travel _ _ _ 0).eq, double] at hm
  simp only [band_value] at hm
  rw [hm, K]
  rw [show weight L u v β = XY.angleWeight (charge L u v) (fun _ => β) 1 from
    Twist.graphWeight_eq _ _ _]
  rfl

section Pin
variable [DecidableEq B]

def seamValue (u v : H → B) (β : ℝ) (σ : SpinTable L B) : ℝ :=
  XY.angleWeight (cutCharge L u v) (fun _ => β) 1 σ

omit [NeZero L] in
theorem off_zero (hL : 2 ≤ L) : (1:Time L) ≠ 0 := by
  have he := ZMod.val_one'' (show 2*L ≠ 1 by omega)
  intro h
  rw [h, ZMod.val_zero] at he
  omega

def side (β : ℝ) (t : Time L) (σ : SpinTable L B) := β * ∑ z : B, XY.im (σ (t,z))

theorem first_value (hL : 2 ≤ L) (u v : H → B) (β : ℝ) (σ : SpinTable L B) :
    Flow.slope (cutCharge L u v) (fun _ => β) (sheet 0) 1 σ = side β 1 σ := by
  rw [sheet_value, side, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [cutCharge, Twist.cut_apply, charge, Twist.edgeCharge_apply, start, stop,
    Twist.fixAngles, wall, off_zero hL, XY.im]

theorem last_value (hL : 2 ≤ L) (u v : H → B) (β : ℝ) (σ : SpinTable L B) :
    Flow.slope (cutCharge L u v) (fun _ => β) (sheet (-1)) 1 σ = -side β (-1) σ := by
  rw [sheet_value, side, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [cutCharge, Twist.cut_apply, charge, Twist.edgeCharge_apply, start, stop,
    Twist.fixAngles, wall, off_zero hL, neg_mul]

theorem locked (hL : 2 ≤ L) (u v : H → B) (β : ℝ) :
    curvature (cutCharge L u v) (fun _ => β) (sheet (0:Time L)) =
      Twist.average (seamValue (L := L) u v β)
        (fun σ => side β (-1) σ * side β 1 σ) := by
  have hd (e : Edge L B H) : sheet (-1) e * sheet 0 e = 0 := by
    obtain ⟨k,z|z⟩ := e
    · have hn : (-1:Time L) ≠ 0 := neg_ne_zero.mpr (off_zero hL)
      simp only [sheet, Sum.elim_inl]
      grind
    simp [sheet]
  have he := cross (seam (L := L) u v β) hd
  rw [(seam (L := L) u v β).eq] at he
  simpa only [first_value hL, last_value hL, XY.angleAverage, XY.partition, seamValue,
    Twist.average, neg_mul, integral_neg, neg_div, neg_neg] using! he

end Pin

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
