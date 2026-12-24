module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Fuel
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Kept
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Climb
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The powers of the potential along the paths. A power lies below the equation of the
paths, and the higher power of its loss is paid by a small multiple of the power
itself and by a moment of the source, continuity/scalar-variance/potential.md
section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open Local (profile)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β t R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Q : Finset Site} {g : Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {V s : Site → SpinConfiguration N → ℝ} {a : ℕ}

theorem pow_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    u ^ (n + 1) - v ^ (n + 1) ≤ (n + 1 : ℕ) * u ^ n * (u - v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ (u - v) * (u ^ (n + 1) - v ^ (n + 1)) := by
      rcases le_total u v with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by linarith [pow_le_pow_left₀ hu h (n + 1)])
      · exact mul_nonneg (by linarith) (by linarith [pow_le_pow_left₀ hv h (n + 1)])
    have h2 := mul_le_mul_of_nonneg_left ih hu
    have h3 : u ^ (n + 1 + 1) - v ^ (n + 1 + 1) = u * (u ^ (n + 1) - v ^ (n + 1)) +
        v ^ (n + 1) * (u - v) := by ring
    have h4 : u * ((n + 1 : ℕ) * u ^ n * (u - v)) = (n + 1 : ℕ) * u ^ (n + 1) * (u - v) := by ring
    rw [h3]
    push_cast at h2 h4 ⊢
    linarith

/-- A power of a nonnegative solution lies below the equation of the paths. -/
theorem Solves.power (hβ : 0 ≤ β) (h : Solves β E V s x) (hV : ∀ y η, 0 ≤ V y η) (n : ℕ) :
    Below β E (fun y η => V y η ^ (n + 1))
      (fun y η => (n + 1 : ℕ) * V y η ^ n * s y η) x := by
  intro η hη
  refine ⟨_, (h η hη).fun_pow (n + 1), ?_⟩
  simp only [swirlAt_zero, Nat.add_sub_cancel]
  have hv := speed_pos hη x
  rw [drift, drift, mul_sub, mul_div_assoc', Finset.mul_sum]
  refine sub_le_sub_right (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) hv.le) _
  have h1 := mul_le_mul_of_nonneg_left (pow_sub_le (hV x η) (hV y η) n) (rate_nonneg hβ E x y η)
  linarith

/-- The exponent of the higher power. -/
def lift (a : ℕ) : ℝ := 1 + 1 / (4 * a)

theorem lift_bounds (ha : 1 ≤ a) : 1 < lift a ∧ lift a ≤ 2 ∧ (a:ℝ) * lift a = a + 1/4 := by
  have h : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h0 : (0:ℝ) < a := by linarith
  have h1 : 0 < 1 / (4 * (a:ℝ)) := by positivity
  have h2 : 1 / (4 * (a:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨by unfold lift; linarith, by unfold lift; linarith, ?_⟩
  unfold lift
  field_simp

/-- The higher power of the loss of a power. -/
theorem loss_rpow_le {u s w : ℝ} {n : ℕ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hw : 0 < w) :
    ((n + 1 : ℕ) * u ^ n * s) ^ lift (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (w * u ^ (n + 1) +
      (1 + w⁻¹ ^ (2 * (n + 1) - 1)) * (1 + s ^ 2) ^ (2 * (n + 1))) := by
  obtain ⟨h1, h2, h3⟩ := lift_bounds (a := n + 1) (by omega)
  set ρ := lift (n + 1)
  have hρ : 0 < ρ := by linarith
  have hn : (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hsplit {v e f : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e) (hef : e ≤ f) : v ^ e ≤ 1 + v ^ f := by
    rcases le_total v 1 with h | h
    · exact (Real.rpow_le_one hv h he).trans (le_add_of_nonneg_right (Real.rpow_nonneg hv f))
    · exact (Real.rpow_le_rpow_of_exponent_le h hef).trans (le_add_of_nonneg_left zero_le_one)
  have h4 : ((n + 1 : ℕ) : ℝ) ^ ρ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by exact_mod_cast h2)
  have h5 : s ^ ρ ≤ 1 + s ^ 2 := by
    rw [← Real.rpow_natCast _ 2]
    exact hsplit hs hρ.le (by exact_mod_cast h2)
  have h6 : (u ^ n) ^ ρ ≤ 1 + u ^ (((n + 1 : ℕ) : ℝ) - 1/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    refine hsplit hu (mul_nonneg (Nat.cast_nonneg n) hρ.le) ?_
    push_cast at h3 ⊢
    nlinarith
  have hs2 : 1 ≤ 1 + s ^ 2 := le_add_of_nonneg_right (sq_nonneg s)
  have h7 := mul_rpow_le_split (a := n + 1) (by omega) hu (zero_le_one.trans hs2) hw
  have h8 : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ (2 * (n + 1)) := le_self_pow₀ hs2 (by omega)
  have hun : 0 ≤ u ^ n := pow_nonneg hu n
  rw [Real.mul_rpow (by positivity) hs, Real.mul_rpow (by positivity) hun]
  calc ((n + 1 : ℕ) : ℝ) ^ ρ * (u ^ n) ^ ρ * s ^ ρ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
        (1 + u ^ (((n + 1 : ℕ) : ℝ) - 1/2)) * (1 + s ^ 2) := by
          have h9 := Real.rpow_nonneg hu (((n + 1 : ℕ) : ℝ) - 1/2)
          gcongr
    _ = ((n + 1 : ℕ) : ℝ) ^ 2 * ((1 + s ^ 2) + (1 + s ^ 2) *
        u ^ (((n + 1 : ℕ) : ℝ) - 1/2)) := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ((1 + s ^ 2) ^ (2 * (n + 1)) + (w * u ^ (n + 1) +
        w⁻¹ ^ (2 * (n + 1) - 1) * (1 + s ^ 2) ^ (2 * (n + 1)))) := by gcongr
    _ = _ := by ring

/-- The mean of the higher power of the loss at one site. -/
theorem exists_loss_le (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (Q : Finset Site) (g : Site → ℝ) (x : Site), 1 ≤ R →
      (∀ y, g y ∈ Icc (0:ℝ) 1) → ∫⁻ η, ENNReal.ofReal (speed β E x η) *
        value (fun y η => (n + 1 : ℕ) * pot β R E Q g y η ^ n * push β R E Q g y η) (x, η) ^
          lift (n + 1) ∂(shade E ν).toMeasure ≤
        ENNReal.ofReal δ * weighed β R E ν Q g (n + 1) x + ENNReal.ofReal C := by
  obtain ⟨K, c, hK, hc, hmom⟩ := exists_push_moment (E := E) hβ hν ha (4 * (n + 1) - 1)
  have he : 4 * (n + 1) - 1 + 1 = 4 * (n + 1) := by omega
  rw [he] at hmom
  let q : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hq : 0 < q := by positivity
  let w := δ / q
  have hw : 0 < w := div_pos hδ hq
  let c₀ := q * (1 + w⁻¹ ^ (2 * (n + 1) - 1)) * 2 ^ (2 * (n + 1))
  have hc₀ : 0 ≤ c₀ := by positivity
  refine ⟨c₀ * (1 + K), by positivity, fun R Q g x hR hg => ?_⟩
  have hR0 : 0 < R := by linarith
  have hu0 := pot_nonneg (Q := Q) hβ.le (fun y => (hg y).1) R E
  have hs0 := push_nonneg β R E Q g
  have hum := measurable_pot hβ.le R E Q g
  have hpm := measurable_push hβ.le R E Q g
  have hrs (η : SpinConfiguration N) : push β R E Q g x η ≤ R ^ 2 * push β R E Q g x η :=
    le_mul_of_one_le_left (hs0 x η) (one_le_pow₀ hR)
  have h1 (η : SpinConfiguration N) : ((n + 1 : ℕ) * pot β R E Q g x η ^ n * push β R E Q g x η) ^
      lift (n + 1) ≤ δ * pot β R E Q g x η ^ (n + 1) +
        c₀ * (1 + (R ^ 2 * push β R E Q g x η) ^ (4 * (n + 1))) := by
    refine (loss_rpow_le (hu0 x η) (hs0 x η) hw).trans ?_
    have h2 : (1 + push β R E Q g x η ^ 2) ^ (2 * (n + 1)) ≤ 2 ^ (2 * (n + 1)) *
        (1 + (R ^ 2 * push β R E Q g x η) ^ (4 * (n + 1))) := by
      set v := R ^ 2 * push β R E Q g x η
      have hv : 0 ≤ v := (hs0 x η).trans (hrs η)
      have h3 : (1 + push β R E Q g x η ^ 2) ^ (2 * (n + 1)) ≤ (1 + v ^ 2) ^ (2 * (n + 1)) :=
        pow_le_pow_left₀ (by positivity) (by linarith [pow_le_pow_left₀ (hs0 x η) (hrs η) 2]) _
      refine h3.trans ?_
      have h4 : v ^ (4 * (n + 1)) = (v ^ 2) ^ (2 * (n + 1)) := by rw [← pow_mul]; ring_nf
      rw [h4]
      have hv2 := sq_nonneg v
      rcases le_total (v ^ 2) 1 with h | h
      · calc (1 + v ^ 2) ^ (2 * (n + 1)) ≤ 2 ^ (2 * (n + 1)) * 1 := by
              rw [mul_one]
              exact pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
      · calc (1 + v ^ 2) ^ (2 * (n + 1)) ≤ (2 * v ^ 2) ^ (2 * (n + 1)) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 2 ^ (2 * (n + 1)) * (v ^ 2) ^ (2 * (n + 1)) := mul_pow _ _ _
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one
    have h5 : q * w = δ := by simp only [w]; field_simp
    calc _ = q * w * pot β R E Q g x η ^ (n + 1) + q * (1 + w⁻¹ ^ (2 * (n + 1) - 1)) *
          (1 + push β R E Q g x η ^ 2) ^ (2 * (n + 1)) := by simp only [q]; ring
      _ ≤ q * w * pot β R E Q g x η ^ (n + 1) + q * (1 + w⁻¹ ^ (2 * (n + 1) - 1)) *
          (2 ^ (2 * (n + 1)) * (1 + (R ^ 2 * push β R E Q g x η) ^ (4 * (n + 1)))) := by gcongr
      _ = _ := by rw [h5]; ring
  have hl0 (η : SpinConfiguration N) : 0 ≤ (n + 1 : ℕ) * pot β R E Q g x η ^ n *
      push β R E Q g x η := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hu0 x η) n))
    (hs0 x η)
  have hρ : 0 ≤ lift (n + 1) := by linarith [(lift_bounds (a := n + 1) (by omega)).1]
  have hz0 (η : SpinConfiguration N) : 0 ≤ (R ^ 2 * push β R E Q g x η) ^ (4 * (n + 1)) :=
    pow_nonneg ((hs0 x η).trans (hrs η)) _
  have h6 (η : SpinConfiguration N) : ENNReal.ofReal (speed β E x η) * value (fun y η =>
      (n + 1 : ℕ) * pot β R E Q g y η ^ n * push β R E Q g y η) (x, η) ^ lift (n + 1) ≤
        ENNReal.ofReal δ * (ENNReal.ofReal (speed β E x η) *
          ENNReal.ofReal (pot β R E Q g x η ^ (n + 1))) + ENNReal.ofReal c₀ *
            (1 + ENNReal.ofReal ((R ^ 2 * push β R E Q g x η) ^ (4 * (n + 1)))) := by
    have h7 : value (fun y η => (n + 1 : ℕ) * pot β R E Q g y η ^ n * push β R E Q g y η) (x, η) ^
        lift (n + 1) ≤ ENNReal.ofReal δ * ENNReal.ofReal (pot β R E Q g x η ^ (n + 1)) +
          ENNReal.ofReal c₀ * (1 + ENNReal.ofReal ((R ^ 2 * push β R E Q g x η) ^
            (4 * (n + 1)))) := by
      rw [value, ENNReal.ofReal_rpow_of_nonneg (hl0 η) hρ, ← ENNReal.ofReal_mul hδ.le,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hz0 η), ← ENNReal.ofReal_mul hc₀,
        ← ENNReal.ofReal_add (mul_nonneg hδ.le (pow_nonneg (hu0 x η) _))
          (mul_nonneg hc₀ (add_nonneg zero_le_one (hz0 η)))]
      exact ENNReal.ofReal_le_ofReal (h1 η)
    refine (mul_le_mul_right h7 _).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq (by ring)) (mul_le_of_le_one_left zero_le
      (ENNReal.ofReal_le_one.mpr (speed_le_one β E x η hβ.le)))
  have hm : Measurable fun η => ENNReal.ofReal δ * (ENNReal.ofReal (speed β E x η) *
      ENNReal.ofReal (pot β R E Q g x η ^ (n + 1))) :=
    ((measurable_speed hβ.le E x).ennreal_ofReal.mul ((hum x).pow_const _).ennreal_ofReal).const_mul _
  refine (lintegral_mono h6).trans ?_
  rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one]
  refine add_le_add le_rfl ?_
  rw [ENNReal.ofReal_mul hc₀, ENNReal.ofReal_add zero_le_one hK, ENNReal.ofReal_one]
  refine mul_le_mul_right (add_le_add le_rfl ?_) _
  refine (hmom R Q g x 0 hR0 hg le_rfl fun _ _ => dist_nonneg).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_of_le_one_right hK ?_
  rw [profile, Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
