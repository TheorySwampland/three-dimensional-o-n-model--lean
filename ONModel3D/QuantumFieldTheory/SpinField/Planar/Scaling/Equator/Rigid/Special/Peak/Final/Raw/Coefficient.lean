module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Magnitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A relative factorization removes all powers of the center and
of the magnification before differentiating the angular integrand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Source.Gate (Coefficient polynomial polynomial_zero safe safe_eq safe_pos coeff coeff_le
  factor factor_pos)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped ContDiff

namespace Angular

variable {P : Tile} {f g : Point 2 → ℝ} {n : ℕ}

theorem slot_eq (s u : ℝ) (x : Point 2) : 1+u*Q s x = D (u*s) x := by
  rw [Source.Motion.D,Q,Q,mul_assoc]

variable (e : Patch P B)
include e

theorem magnitude_pos : 0 < magnitude P :=
  div_pos (mul_pos (mul_pos (mul_pos (pow_pos e.fast _) e.curve) (exp_pos _)) e.centre)
    (D_pos e.curve.le _)

theorem core_eq (x : Point 2) (i : Fin 3) :
    core i (data P x i) =ᶠ[𝓝 0] fun v => factorAt P i (x+v) / magnitude P := by
  let a := coeff (P.u*P.s) (P.source x) P.side
  let d := coeff P.s (P.source x) P.side
  have he (v) : P.source (x+v) = P.source x + P.side • v := by
    rw [Tile.source,Tile.source,smul_add,add_assoc]
  have hp := e.fast
  have hq := e.centre
  have hr := e.curve
  have hu := mul_nonneg e.time.1 hr.le
  have hd := D_pos hr.le P.center
  have hh := D_pos hr.le (P.source x)
  have ht := D_pos hu (P.source x)
  filter_upwards [safe_local a] with v hv
  have hs := factor_pos hr.le (P.source x) P.side v
  have hv' := factor_pos hu (P.source x) P.side v
  change multiplier P x * polynomial d v ^ 5 / safe (polynomial a v)^6 *
    (P.source x i / ‖P.center‖ + P.side / ‖P.center‖ * v i) = _
  rw [hv.1,factorAt,he,Real.exp_ofNat_mul]
  simp only [multiplier,Patch.first,Source.Motion.J,b,slot_eq,Source.Gate.factor e.curve.le,
    Source.Gate.factor hu,Pi.smul_apply,smul_eq_mul,Pi.add_apply,magnitude]
  unfold a d
  field_simp
  ring

omit e in
theorem factor_uniform :
    ∃ C ≥ (1:ℝ), ∀ {P B}, Patch P B → ∀ i : Fin 3,
      ∀ x : Point 2, ‖x‖ ≤ 1 → Budget (factorAt P i) x (magnitude P*C) := by
  choose K hK hk using fun i => uniform (core_regular i)
  obtain ⟨C,hc⟩ := (finite_range K).bddAbove
  have h (i : Fin 3) : K i ≤ C := hc (mem_range_self i)
  refine ⟨C,(hK 0).trans (h 0),?_⟩
  intro P B e i x hx
  have hm := magnitude_pos e
  have hr := factor_regular P e.curve e.time.1 i
  have hh := (hk i _ (data_le e hx i) x _ (hr.div_const (magnitude P)) (core_eq e x i)).scale hm.le
  have he : (fun y => magnitude P * (factorAt P i y/magnitude P)) = factorAt P i :=
    funext fun y => mul_div_cancel₀ _ hm.ne'
  rw [he] at hh
  exact ⟨hr,fun j hj V hV => (hh.bound j hj V hV).trans
    (mul_le_mul_of_nonneg_left (h i) hm.le)⟩

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
