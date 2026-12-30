module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same primitive and the same scalar correction are valid on
every subinterval of adjacent radii. A local Hölder bound controls
all the oscillations used on the way. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set
open QFTInfra.Foundation (Point)
open Rigid.Special.WallFilter (Reading Polar)

def Chain (F : Frame) (T : Rate F.ν) (C a r x l b : ℝ) : Prop :=
  ∀ u ∈ Icc l b, ∀ v ∈ Icc u (2*u), F.Transition T u v C a r x

variable {F : Frame} {T : Rate F.ν} {u v C a r x l b d σ H : ℝ} {z : Site} {f : Point 2 → ℝ}

theorem chain_of_primitive (T : Rate F.ν) {M c : ℝ} (ht : 0 ≤ F.t)
    (p : Primitive F.ν F.V (exp F.t) M c C r a F.A)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : r ∈ Icc 0 1)
    (hb : b ≤ 1) (hR : 128 ≤ l*exp F.t)
    (hx : 0 ≤ c*M) (hM : exp (-(c*M)) ≤ l/64) (hp : Polar F.V)
    (hV : ∀ i, Reading F.ν (l/64*exp F.t/2) (F.V i)) :
    F.Chain T C a r (c*M) l b := by
  intro u hu v hv
  have hh := mul_le_mul_of_nonneg_right hu.1 (exp_pos F.t).le
  have hl : 0 < l := by linarith only [hM,exp_pos (-(c*M))]
  have hu' := hu.2.trans hb
  refine transition T ht p hC ha hr ⟨hl.trans_le hu.1,hu'⟩ hv (hR.trans hh)
    ⟨by linarith only [hM,hu.1],by linarith only [hu',one_le_exp hx]⟩ hp ?_
  exact fun i => (hV i).mono (by linarith only [hh])

theorem oscillation_of_holder (hσ : 0 < σ) (hh : 0 ≤ H) (hu : 0 < u) (hub : u ≤ b)
    (hf : ∀ x, dist x (F.position z) ≤ 34*b →
      |f x - f (F.position z)| ≤ H * dist x (F.position z)^σ) :
    F.Oscillation z u f (H * 34^σ * u^σ) := by
  intro x hx
  rw [mul_assoc,← mul_rpow (by norm_num) hu.le]
  exact (hf x (hx.trans (mul_le_mul_of_nonneg_left hub (by norm_num)))).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hx hσ.le) hh)

theorem Chain.slice (h : F.Chain T C a r x l b) (hu : l ≤ u) (hv : v ≤ b) :
    F.Chain T C a r x u v :=
  fun _ hw => h _ ⟨hu.trans hw.1,hw.2.trans hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
