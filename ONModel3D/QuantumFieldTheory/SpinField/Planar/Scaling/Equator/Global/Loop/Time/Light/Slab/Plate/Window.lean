module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Event.Ordinary
import Mathlib.Tactic.Ring

/-! # Price bounds for ordinary and tilted periodic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open Slab.Tilt (Layer halfMap transfer)

def reference (T m b : ℕ+) : ℝ := (T.val:ℝ) * m.val * b.val * Flat.pressure

/-- Common control of all tori used in a window experiment. -/
structure Budget (n r : ℕ) (T m b : ℕ+) (a M : ℝ) : Prop where
  price : Band.Price n r (2*T.val) a
  reserve : 2 ≤ r
  first : r ≤ m.val
  second : r ≤ b.val
  first_dvd : m.val ∣ T.val
  second_dvd : b.val ∣ T.val
  first_even : Even m.val
  second_even : Even b.val
  cost : (T.val:ℝ) * m.val * b.val * (a - Flat.pressure) ≤ M

/-- A window whose reflected copies close up after an even number of pairs. -/
structure Window (T : ℕ+) (h R r : ℕ) : Prop where
  margin : r ≤ R
  room : 32*R ≤ h
  short : 2*h ≤ T.val
  copies : ∃ p : ℕ, 0 < p ∧ Even p ∧ p*h = T.val

variable {n r : ℕ} {T m b : ℕ+} {a M : ℝ} {I : Type*}

def average (T m b : ℕ+) (S : Finset I) (E : I → Event n) : ℂ :=
  (Real.exp (-reference T m b):ℂ) * total (Flat.layer n m b)
    (fun x : ZMod T.val → Flat.Layer n m b => ∏ i ∈ S, (E i).value x)

theorem average_swap (T m b : ℕ+) (S : Finset I) (E : I → Event n) :
    average T m b S E = average T b m S (fun i => (E i).swap) := by
  have he : reference T m b = reference T b m := by unfold reference; ring
  rw [average,average,he,Event.total_swap]

namespace Budget

variable (h : Budget n r T m b a M)

include h

theorem swap : Budget n r T b m a M where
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
    (Flat.layer n m b ^ r).trace.re ≤ Real.exp (r*(m.val*(b.val*a))) := by
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  have hm' := h.first
  let q : ℕ+ := ⟨r,by omega⟩
  exact (Flat.trace_re n q m b).trans_le
    (h.price.flat q m b le_rfl (show r ≤ _ by omega) h.first (by omega) h.second (by omega))

theorem angle_trace :
    (transfer n T b ^ r).trace.re ≤ Real.exp (r*(2*(T.val*(b.val*a)))) := by
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  have hm' := h.first
  let q : ℕ+ := ⟨r,by omega⟩
  change (transfer n T b ^ q.val).trace.re ≤ _
  rw [Tilt.transfer_trace,Complex.ofReal_re]
  exact h.price.tilt q T b le_rfl (show r ≤ _ by omega) (by omega) (by omega)
    h.second (by omega) h.second_even

theorem time_norm :
    ‖Flat.layer n m b‖ ≤ Real.exp (m.val*(b.val*a)) := by
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  exact h.price.norm_flat (by omega) m b h.first (by omega) h.second (by omega)

theorem angle_norm :
    ‖halfMap n T b‖ ≤ Real.exp (T.val*(b.val*a)) := by
  have h₀ : (Tilt.half n T b)ᵀ.map Complex.ofRealHom = (halfMap n T b)ᴴ := by
    ext i j
    simp [Tilt.halfMap,conjTranspose_apply]
  have he : ‖transfer n T b‖ = ‖halfMap n T b‖^2 := by
    rw [transfer,Matrix.map_mul,h₀,← Matrix.star_eq_conjTranspose,CStarRing.norm_self_mul_star,pow_two]
  have hr := h.reserve
  have hm := h.first_le
  have hb := h.second_le
  have hm' := h.first
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by decide : 2 ≠ 0)).mp ?_
  rw [← he,← Real.exp_natCast_mul,Nat.cast_ofNat]
  exact h.price.norm_tilt (by omega) T b (by omega) (by omega) h.second (by omega) h.second_even

theorem time_cost : (T.val:ℝ)*(m.val*(b.val*a))-reference T m b ≤ M := by
  refine le_trans (le_of_eq ?_) h.cost
  unfold reference
  ring

theorem angle_cost : (m.val:ℝ)*(T.val*(b.val*a))-reference T m b ≤ M := by
  refine le_trans (le_of_eq ?_) h.cost
  unfold reference
  ring

end Budget

theorem Placed.bounded {S : Finset I} {E : I → Event n} {s τ : ℤ} {h R : ℕ}
    (hp : Placed S E T m b s τ h R)
    (hc : Budget n r T m b a M) (hw : Window T h R r) :
    Bounded (halfMap n T b) (T.val*(b.val*a)) s h
      (fun x : ZMod m.val → Layer n T b => ∏ i ∈ S, (E i).angled x) := by
  have hR := hc.reserve.trans hw.margin
  obtain ⟨F,hf,he⟩ := hp.realize hR
  obtain ⟨p,hp',hpe,hlen⟩ := hw.copies
  exact Bounded.of_read _ he (hf.open_bound T hR hw.room hw.short p hp' hpe hlen τ
    (by have := hc.reserve; omega) hw.margin hc.price hc.second
    (hc.second_le.trans (by omega)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
