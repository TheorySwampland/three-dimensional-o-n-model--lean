module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.CutoffStep
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeWindow

/-! The real estimate and the joint complex estimate for dyadic cutoffs.
They are uniform in all spatial variables. The coefficient D is the same
for every number of letters, every word and every spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {h : Reflected M (coordinateFieldMirror 0)} {V : PointFamily h K}
  (A : TimeCutoff V) {k : ℕ} {t q : ℝ}

open Vacuum (timeWindow timeQ)

def coefficient : ℝ := max 65536 (max A.q₀ (32 * (1 + |log (gain A.c)|)))

theorem coefficient_large : 65536 ≤ coefficient A := le_max_left _ _

theorem coefficient_one : 1 ≤ coefficient A := by linarith [coefficient_large A]

theorem coefficient_gain : 32 * (1 + |log (gain A.c)|) ≤ coefficient A :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem scale_ok (k j : ℕ) :
    A.q₀ * log (exp 1 + k) ≤ scale (coefficient A) (k+1) j := by
  refine le_trans ?_ (scale_base (coefficient_one A) (k+1) j)
  have he : A.q₀ ≤ coefficient A := (le_max_left _ _).trans (le_max_right _ _)
  exact mul_le_mul he (log_le_log (by positivity) (by push_cast; linarith))
    (zero_le_one.trans (log_letters k)) (zero_le_one.trans (coefficient_one A))

def dyadic (t : ℝ) (l : Fin (k+1) → Fin N) (j : ℕ) :=
  cutoff A t l (scale (coefficient A) (k+1) j)

theorem weight_tail {s j : ℕ} {u : ℝ}
    (hu : exp (scale (coefficient A) s j / 32) ≤ u) :
    weight A t s (scale (coefficient A) s j) * exp (-u) ≤
      (sqrt (A.B t))^s * (1/2:ℝ)^(j+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_scale (coefficient_large A) hu)
    (by positivity : 0 ≤ (sqrt (A.B t))^s))
  unfold weight radius
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- The complex difference estimate on any fixed sufficiently deep window. -/
theorem dyadic_sub [NeZero k] (hd : ChartDensity M K) (ht : 0 < t)
    (l : Fin (k+1) → Fin N) {z : OSIITimeGapSpace k} (hz : z ∈ timeWindow k t)
    (y : Section43SpatialSpace 2 k) {j : ℕ}
    (hq : timeQ (coefficient A) z ≤ scale (coefficient A) (k+1) j) :
    ‖dyadic A t l (j+1) z y - dyadic A t l j z y‖ ≤
      (sqrt (A.B t))^(k+1) * (1/2:ℝ)^(j+1) := by
  let δ := osiiTimeBoundaryDistance k z
  let r := scale (coefficient A) (k+1) j
  have hz' := Vacuum.timeWindow_subset ht hz
  have hδ : 10*t < δ := (Vacuum.lt_gap_iff hz').mpr hz
  have hp : 0 < δ := Vacuum.gap_pos hz'
  have hm : δ ≤ ‖z‖ := Vacuum.gap_le_norm hz'
  have hx : 0 < ‖z‖ / δ := div_pos (hp.trans_le hm) hp
  have hh : threshold (coefficient A) (k+1) (‖z‖/δ) ≤ r := by
    simpa only [threshold,timeQ,Nat.cast_add,Nat.cast_one,δ,r] using hq
  have hu := gain_exp (gain_pos A.c_pos) (coefficient_gain A) hx hh
  rw [inv_div] at hu
  have hr : 1 ≤ r := scale_one (coefficient_one A) _ _
  let F (u : Fin k → ℂ) := cutoff A t l (2*r) u y - cutoff A t l r u y
  have hf : DifferentiableOn ℂ F (region k t) :=
    (cutoff_holomorphic A t l (2*r) y).sub (cutoff_holomorphic A t l r y)
  unfold dyadic
  rw [scale_succ]
  exact (propagate ht hδ hm (Vacuum.gap_le_re hz') le_rfl hf
    (weight_nonneg A t (k+1) r) A.c_pos
    (fun _ hu => cutoff_sub_bound A ht l hr hu y)
    (fun _ hτ => cutoff_sub_error A hd ht l hr (scale_ok A k j) hτ y)).trans
    (weight_tail A hu)

/-- On the real axis the very same dyadic sequence approximates the
prescribed ordered moment density. -/
theorem dyadic_real (hd : ChartDensity M K) (ht : 0 < t)
    (l : Fin (k+1) → Fin N) {τ : Fin k → ℝ} (hτ : ∀ j, t < τ j)
    (y : Section43SpatialSpace 2 k) {j : ℕ}
    (hq : threshold (coefficient A) (k+1) 1 ≤ scale (coefficient A) (k+1) j) :
    ‖dyadic A t l j (fun a => τ a) y - realValue K l τ y‖ ≤
      (sqrt (A.B t))^(k+1) * (1/2:ℝ)^(j+1) := by
  let r := scale (coefficient A) (k+1) j
  have hr : 1 ≤ r := scale_one (coefficient_one A) _ _
  have hg : gain A.c ≤ A.c :=
    div_le_self A.c_pos.le (by linarith [two_le_pi,self_le_sinh_iff.mpr pi_pos.le])
  have hu := gain_exp (gain_pos A.c_pos) (coefficient_gain A) zero_lt_one hq
  rw [inv_one,mul_one] at hu
  refine (cutoff_error A hd ht l hr (scale_ok A k j) hτ y).trans (le_trans ?_
    (weight_tail A (hu.trans (mul_le_mul_of_nonneg_right hg (exp_pos _).le))))
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold weight
  rw [Nat.cast_add,Nat.cast_one]
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])
    (pow_le_pow_left₀ (radius_nonneg A t r) (radius_mono A t (by linarith : r ≤ 2*r)) _)
    (pow_nonneg (radius_nonneg A t r) _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
