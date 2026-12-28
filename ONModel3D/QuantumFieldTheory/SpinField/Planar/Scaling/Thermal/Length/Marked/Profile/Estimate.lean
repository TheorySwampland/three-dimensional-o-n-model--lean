module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Restrict
import Mathlib.Tactic.FieldSimp

/-! The marked radius is the denominator in the one-sided history.
Its integral lattice representative also controls every fixed
multiple, without any assumption at intervening radii. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Decay.Flat (mesh mesh_val mesh_vanishing)
open Reheat (profile observation distance distance_limit distance_top)
open Return (Schedule Family rowUnit)
open FirstZero.Return (Tail)
open scoped Topology

variable {D α B c : ℝ} {s : Schedule D} {E : Set ℕ} {F : Tail → FieldLaw 2} {U : Tail}

def Root (s : Schedule D) (U : Tail) (α B y : ℝ) : Prop :=
  ∀ᶠ k in (U.val : Filter ℕ),
    (distance (mesh (s.u k)) y : ℝ) = y * 2^(s.u k) ∧
    Charge.Regular (X (s.b k)) (1+α) B (distance (mesh (s.u k)) y)

theorem integer_distance {n v : ℕ} {y : ℝ} (he : (2:ℝ)^v = y * 2^n) :
    distance (mesh n) y = 2^v := by
  rw [distance, mesh_val, inv_inv, ← he, show (2:ℝ)^v = ((2^v:ℕ):ℝ) by simp, Nat.floor_natCast]

theorem History.root (h : History s E α B) (hu : E ∈ U.val) : Root s U α B 1 := by
  have he : ∀ᶠ k in (U.val : Filter ℕ), k ∈ E := hu
  filter_upwards [he, h.filter_mono U.property] with k hk hs
  rw [integer_distance (v := s.u k) (one_mul _).symm, Nat.cast_pow, Nat.cast_two, one_mul]
  exact ⟨rfl, hs hk⟩

private theorem lattice_compare {β : Band} {x y z L : ℕ} {δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hx : 1 ≤ x) (hxy : x ≤ y) (hz : z ≤ L*y)
    (hr : Charge.Regular (X β) (1+α) B y)
    (hl : δ * Threshold.boxDensity (XY.freeState β) y ≤
      Critical.Drop.axial (XY.freeState β) (L*y)) :
    Critical.Drop.axial (XY.freeState β) x ≤
      pointDecayConstant * B / δ * ((y:ℝ)/x)^(2-α) * Critical.Drop.axial (XY.freeState β) z := by
  have hu := in_band β.property
  have hs := free_regular hu
  have hp := pointDecayConstant_pos
  have he := Record.Axis.density_of_ratio (C := B) (p := 1+α) hs hx (hx.trans hxy)
    ((div_le_iff₀ (positive hu y)).mpr (hr x hx hxy))
  rw [show (3:ℝ)-(1+α) = 2-α by ring] at he
  refine (Record.Axis.regular_upper hs hx).trans ((mul_le_mul_of_nonneg_left he hp.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl.trans (hs.axial_antitone hz)) (by positivity))
  exact le_of_eq (by field_simp)

theorem compare (hF : Family s F) (hα : 0 < α) (hB : 0 < B) {b : ℝ} (hb : 0 < b) :
    ∃ K > (0:ℝ), ∀ {U : Tail} {y : ℝ}, Root s U α B y →
      ∀ x : ℝ, 0 < x → x ≤ y →
        profile (F U) x ≤ K * (y/x)^(2-α) * profile (F U) (b*y) := by
  obtain ⟨L, hL⟩ := exists_nat_gt b
  obtain ⟨N, δ, _, hδ, hm⟩ := Record.Axis.restricted_multiple L
    (le_add_of_nonneg_right hα.le) hB
  have hp := pointDecayConstant_pos
  refine ⟨pointDecayConstant * B / δ, by positivity, ?_⟩
  intro U y hy x hx hxy
  obtain ⟨a, ha, hv, hl⟩ := hF.realize (U := U) (E := {k |
    (distance (mesh (s.u k)) y : ℝ) = y * 2^(s.u k) ∧
    Charge.Regular (X (s.b k)) (1+α) B (distance (mesh (s.u k)) y)}) hy
  have hy' := hx.trans_le hxy
  have hu := s.grows.comp ha
  have hf := mesh_vanishing hu
  let t (i : ℕ) := (distance (mesh (s.u (a i))) y : ℝ) / distance (mesh (s.u (a i))) x
  have ht : Tendsto t atTop (𝓝 (y / x)) := by
    refine ((distance_limit hf hy').div (distance_limit hf hx) hx.ne').congr ?_
    exact fun i => mul_div_mul_left _ _ (mesh (s.u (a i))).property.ne'
  have hr := ((ht.rpow_const (p := 2-α) (.inl (div_pos hy' hx).ne')).const_mul
    (pointDecayConstant * B / δ)).mul (Return.observation_limit hu hl (mul_pos hb hy'))
  refine le_of_tendsto_of_tendsto (Return.observation_limit hu hl hx) hr ?_
  filter_upwards [hv,(distance_top hf hx).eventually_ge_atTop 1,
    (distance_top hf hy').eventually_ge_atTop N] with i hi h₁ h₂
  obtain ⟨he, hreg⟩ := hi
  let n := s.u (a i)
  have hle : distance (mesh n) x ≤ distance (mesh n) y :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (inv_pos.mpr (mesh n).property).le)
  have hL' : distance (mesh n) (b*y) ≤ L * distance (mesh n) y := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, he]
    unfold distance
    rw [mesh_val, inv_inv, mul_assoc]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hL.le (by positivity))
  have hs := lattice_compare hB hδ h₁ hle hL' hreg
    (hm (free_regular (in_band (s.b (a i)).property)) h₂ hreg)
  dsimp only [observation]
  rw [mul_left_comm (pointDecayConstant * _ / _ * _)]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
