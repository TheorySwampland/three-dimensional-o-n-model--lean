module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enlarge the testing radius by a square root. This gives a single admissible scale for the argument and the translated lower displacement at every fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Filter Asymptotics Meet Meet.Green
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type*} [NormedAddCommGroup X]

def radius (a : σ → ℝ) := rate a (1/2)
def room (a : σ → ℝ) := rate (radius a) (9/10)

theorem positive (ha : PositiveScale f a) : PositiveScale f (radius a) :=
  ⟨Eventually.of_forall (fun s => rate_pos _ _ s),rate_small ha (by norm_num)⟩

theorem room_positive (ha : PositiveScale f a) : PositiveScale f (room a) :=
  ⟨Eventually.of_forall (fun s => rate_pos _ _ s),rate_small (positive ha) (by norm_num)⟩

theorem window_radius (a : σ → ℝ) (s : σ) :
    window (radius a) s = 1 + window a s/2 := by
  rw [window,radius,rate,Real.log_exp]
  ring

theorem radius_square (a : σ → ℝ) (s : σ) :
    radius a s * radius a s = rate a 1 s := by
  rw [radius,rate_mul]
  norm_num

theorem included (ha : PositiveScale f a) {x : σ → X} (hx : x =O[f] a) :
    ∀ᶠ s in f, ‖x s‖ ≤ radius a s := by
  obtain ⟨C,hC,h⟩ := (hx.trans (scale_rate ha)).exists_pos
  have hl := (positive ha).zero
  filter_upwards [h.bound,(hl.const_mul C).eventually_le_const (by simp : C*0 < 1)]
    with s hs hc
  rw [Real.norm_of_nonneg (rate_pos _ _ _).le,← radius_square,← mul_assoc] at hs
  exact hs.trans (mul_le_of_le_one_left (rate_pos ..).le hc)

theorem inside (ha : PositiveScale f a) : rate a (9/10) =O[f] room a := by
  apply IsBigO.of_bound (exp 1)
  filter_upwards [ha.large] with s hs
  rw [Real.norm_of_nonneg (rate_pos ..).le,room,Real.norm_of_nonneg (rate_pos ..).le,
    rate, rate, ← Real.exp_add,Real.exp_le_exp,window_radius]
  linarith only [hs]

theorem pay_room (ha : PositiveScale f a) (N : ℕ) :
    (fun s => room a s ^ (4*N)) =O[f] fun s => a s ^ N := by
  simp only [room,rate_pow]
  apply ha.exponent
  filter_upwards [ha.large] with s hs
  rw [window_radius]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) N,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (zero_le_one.trans hs)]

theorem pay_radius (ha : PositiveScale f a) (N m : ℕ) (hm : 2*N ≤ m) :
    rate (radius a) (m+1/2) =O[f] fun s => a s ^ N := by
  apply ha.exponent
  filter_upwards [ha.large] with s hs
  rw [window_radius]
  have h : 2 * (N:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans hs),hs,Nat.cast_nonneg (α := ℝ) m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
