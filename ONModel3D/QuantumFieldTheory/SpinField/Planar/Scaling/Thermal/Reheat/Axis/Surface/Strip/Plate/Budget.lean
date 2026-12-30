module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Geometry
import Mathlib.Tactic.Ring

/-! A single pressure budget controls both orientations of the
tilted windows and the ordinary periodic trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Matrix
open scoped Matrix.Norms.L2Operator

def reference (β : Length.Band) (T m b : ℕ+) : ℝ := (T.val:ℝ) * m.val * b.val * Strip.Flat.pressure β

/-- Common control of all tori used in a window experiment. -/
structure Budget (β : Length.Band) (n r : ℕ) (T m b : ℕ+) (a M : ℝ) : Prop where
  price : Strip.Band.Price β n r (2*T.val) a
  reserve : 2 ≤ r
  first : r ≤ m.val
  second : r ≤ b.val
  first_dvd : m.val ∣ T.val
  second_dvd : b.val ∣ T.val
  first_even : Even m.val
  second_even : Even b.val
  cost : (T.val:ℝ) * m.val * b.val * (a - Strip.Flat.pressure β) ≤ M

variable {β : Length.Band} {n r : ℕ} {T m b : ℕ+} {a M : ℝ}

namespace Budget

variable (h : Budget β n r T m b a M)

include h

theorem swap : Budget β n r T b m a M where
  price := h.price
  reserve := h.reserve
  first := h.second
  second := h.first
  first_dvd := h.second_dvd
  second_dvd := h.first_dvd
  first_even := h.second_even
  second_even := h.first_even
  cost := by rw [mul_right_comm (T.val:ℝ) (b.val:ℝ)]; exact h.cost

theorem first_le : m.val ≤ T.val := Nat.le_of_dvd T.pos h.first_dvd

theorem second_le : b.val ≤ T.val := Nat.le_of_dvd T.pos h.second_dvd

theorem time_trace :
    (Strip.Flat.layer β n m b ^ r).trace.re ≤ Real.exp (r*(m.val*(b.val*a))) := by
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  have hm' := h.first
  let q : ℕ+ := ⟨r,by omega⟩
  exact (Strip.Flat.trace_re β n q m b).trans_le
    (h.price.flat q m b le_rfl (show r ≤ _ by omega) h.first (by omega) h.second (by omega))

theorem angle_trace :
    (Strip.Tilt.transfer β n T b ^ r).trace.re ≤ Real.exp (r*(2*(T.val*(b.val*a)))) := by
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  have hm' := h.first
  let q : ℕ+ := ⟨r,by omega⟩
  change (Strip.Tilt.transfer β n T b ^ q.val).trace.re ≤ _
  rw [Strip.Tilt.transfer_trace,Complex.ofReal_re]
  exact h.price.tilt q T b le_rfl (show r ≤ _ by omega) (by omega) (by omega)
    h.second (by omega) h.second_even

theorem time_norm :
    ‖Strip.Flat.layer β n m b‖ ≤ Real.exp (m.val*(b.val*a)) := by
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  exact h.price.norm_flat (by omega) m b h.first (by omega) h.second (by omega)

theorem angle_norm :
    ‖Strip.Tilt.halfMap β n T b‖ ≤ Real.exp (T.val*(b.val*a)) := by
  have h₀ : (Strip.Tilt.half β n T b)ᵀ.map Complex.ofRealHom = (Strip.Tilt.halfMap β n T b)ᴴ := by
    ext i j
    simp [Strip.Tilt.halfMap,conjTranspose_apply]
  have he : ‖Strip.Tilt.transfer β n T b‖ = ‖Strip.Tilt.halfMap β n T b‖^2 := by
    rw [Strip.Tilt.transfer,Matrix.map_mul,h₀,← Matrix.star_eq_conjTranspose,CStarRing.norm_self_mul_star,pow_two]
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  have hm' := h.first
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by decide : 2 ≠ 0)).mp ?_
  rw [← he,← Real.exp_natCast_mul,Nat.cast_ofNat]
  exact h.price.norm_tilt (by omega) T b (by omega) (by omega) h.second (by omega) h.second_even

theorem time_cost : (T.val:ℝ)*(m.val*(b.val*a))-reference β T m b ≤ M := by
  refine le_trans (le_of_eq ?_) h.cost
  unfold reference
  ring

theorem angle_cost : (m.val:ℝ)*(T.val*(b.val*a))-reference β T m b ≤ M := by
  refine le_trans (le_of_eq ?_) h.cost
  unfold reference
  ring

end Budget

theorem budget {d : ℕ+} {h D E q₁ q₂ R : ℕ} (g : Light.Slab.Inner.Geometry T d h D E q₁ q₂ R)
    {a : ℝ} {m : ℕ} (hm : 0 < m) (hr : 2*m ≤ R)
    (hp : Strip.Band.Price β n (2*m) (2*T.val) a)
    (hcost : (T.val:ℝ) * (2*d.val) * (2*(h+1)) * (a - Strip.Flat.pressure β) ≤ m) :
    Budget β n (2*m) T (2*d) (Chess.period 2 h) a m := by
  have hx := g.x_margin
  have hy := g.y_margin
  refine ⟨hp,by omega,?_,?_,(Light.Slab.Inner.periods g.x_period).1,(Light.Slab.Inner.periods g.y_period).1,
    ⟨d.val,two_mul _⟩,⟨h+1,two_mul _⟩,?_⟩
  · change 2*m ≤ 2*d.val
    omega
  · change 2*m ≤ 2*(h+1)
    omega
  · change (T.val:ℝ) * (((2*d.val:ℕ)):ℝ) * ((2*(h+1):ℕ):ℝ) * _ ≤ _
    push_cast
    exact hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
