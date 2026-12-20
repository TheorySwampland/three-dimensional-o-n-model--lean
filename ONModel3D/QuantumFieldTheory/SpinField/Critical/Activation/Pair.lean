module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace

/-! Single-step logarithmic difference of the partition function
in os/vector/activate.md (2). Both signs have slope of modulus 1/2,
and both products of positive readings are at least 1/4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} [AddCommGroup T] [Fintype T]
  {g : Weight T i j} {β : ℝ} {q : Site →+ T}

theorem abs_log_le_four {x y : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) :
    |Real.log x - Real.log y| ≤ 4 * |x-y| := by
  have h (a b : ℝ) (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) :
      Real.log a - Real.log b ≤ 4 * |a-b| := by
    have hp : 0 < b := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < a) hp)
    rw [Real.log_div (by linarith) hp.ne'] at hl
    refine hl.trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [le_abs_self (a-b),mul_le_mul_of_nonneg_left hb (abs_nonneg (a-b))]
  exact abs_sub_le_iff.mpr ⟨h x y hx hy,by rw [abs_sub_comm x y]; exact h y x hy hx⟩

theorem avg_leg (β : ℝ) (q : Site →+ T) (hg : IsChargeWeight i j g) (l : Leg T i j) :
    avg β q g l.value = 1 + slope l.sign * avg β q g (component l.axis.val l.pos) := by
  let X := component l.axis.val l.pos
  have hc : Continuous X := continuous_component _ _
  change avg β q g (fun η => 1 + slope l.sign * X η) = _
  rw [avg_add β q hg continuous_const (hc.const_mul _),avg_const β q hg,avg_const_mul]

theorem avg_leg_mul (β : ℝ) (q : Site →+ T) (hg : IsChargeWeight i j g) (l : Leg T i j)
    {F : PeriodicConfig N T → ℝ} (hF : Continuous F) :
    avg β q g (fun η => l.value η * F η) = avg β q g F +
      slope l.sign * avg β q g (fun η => component l.axis.val l.pos η * F η) := by
  let X := component l.axis.val l.pos
  have hc : Continuous X := continuous_component _ _
  have he (η) : l.value η * F η = F η + slope l.sign * (X η * F η) := by
    change (1 + slope l.sign * X η) * F η = _
    ring
  simp only [he]
  have hcont : Continuous fun η => slope l.sign * (X η * F η) :=
    (hc.mul hF).const_mul _
  rw [avg_add β q hg hF hcont,avg_const_mul]

theorem CovarianceBound.legs (hc : CovarianceBound β q i j) (hg : IsChargeWeight i j g)
    (a b : Leg T i j) :
    |avg β q g (fun η => a.value η * b.value η) - avg β q g a.value * avg β q g b.value| ≤
      (1/4) * kernel β q g a.pos b.pos := by
  let X := component a.axis.val a.pos
  let Y := component b.axis.val b.pos
  have hx : Continuous X := continuous_component _ _
  have he : avg β q g (fun η => a.value η * b.value η) -
      avg β q g a.value * avg β q g b.value =
      slope a.sign * slope b.sign *
        (avg β q g (fun η => X η * Y η) - avg β q g X * avg β q g Y) := by
    rw [avg_leg_mul β q hg a b.continuous_value,
      show (fun η => component a.axis.val a.pos η * b.value η) =
        (fun η => b.value η * X η) by funext η; exact mul_comm _ _,
      avg_leg_mul β q hg b hx,avg_leg β q hg a,avg_leg β q hg b,
      show (fun η => component b.axis.val b.pos η * X η) =
        (fun η => X η * Y η) by funext η; exact mul_comm _ _]
    dsimp only [X,Y]
    ring
  rw [he,abs_mul,abs_mul,abs_slope,abs_slope,show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  exact mul_le_mul_of_nonneg_left (hc.coordinate hg _ _ _ _) (by norm_num)

def logZ (β : ℝ) (q : Site →+ T) (g : Weight T i j) : ℝ :=
  Real.log (chargePartition β q i j g)

theorem logZ_step (β : ℝ) (q : Site →+ T) (hg : IsChargeWeight i j g)
    {f : Weight T i j} (hf : IsChargeWeight i j f) :
    logZ β q (g*f) - logZ β q g = Real.log (avg β q g (multiplier f)) := by
  rw [logZ,logZ,avg_multiplier,Real.log_div ((admissible_mul hg hf).partition_pos _ _).ne'
    (hg.partition_pos _ _).ne']

theorem CovarianceBound.logZ_pair (hc : CovarianceBound β q i j)
    (hg : IsChargeWeight i j g) (a b : Leg T i j) :
    |logZ β q (g * a.weight * b.weight) - logZ β q (g * b.weight) -
      (logZ β q (g * a.weight) - logZ β q g)| ≤ kernel β q g a.pos b.pos := by
  have h1 (l : Leg T i j) : 1/2 ≤ avg β q g l.value :=
    (avg_bounds β q hg l.continuous_value l.value_bounds).1
  have h2 : 1/4 ≤ avg β q g (fun η => a.value η * b.value η) := by
    apply le_trans _ (avg_mono β q hg (continuous_const (y := (1/4:ℝ)))
      (a.continuous_value.mul b.continuous_value) (fun η => ?_))
    · rw [avg_const β q hg]
    · rw [show (1/4:ℝ) = 1/2 * (1/2) by norm_num]
      exact mul_le_mul (a.value_bounds η).1 (b.value_bounds η).1
        (by norm_num) (le_trans (by norm_num) (a.value_bounds η).1)
  have h3 : 1/4 ≤ avg β q g a.value * avg β q g b.value := by
    rw [show (1/4:ℝ) = 1/2 * (1/2) by norm_num]
    exact mul_le_mul (h1 a) (h1 b) (by norm_num) (le_trans (by norm_num) (h1 a))
  have ha (l : Leg T i j) : logZ β q (g*l.weight) - logZ β q g =
      Real.log (avg β q g l.value) := by
    rw [logZ_step β q hg l.admissible,show multiplier l.weight = l.value from
      funext l.multiplier_weight]
  have hab : logZ β q (g*a.weight*b.weight) - logZ β q g =
      Real.log (avg β q g (fun η => a.value η * b.value η)) := by
    rw [mul_assoc,logZ_step β q hg (admissible_mul a.admissible b.admissible)]
    simp only [show multiplier (a.weight*b.weight) =
      (fun η => a.value η * b.value η) by funext η; rw [multiplier_mul,
        Leg.multiplier_weight,Leg.multiplier_weight]]
  have hpos (l : Leg T i j) : 0 < avg β q g l.value := lt_of_lt_of_le (by norm_num) (h1 l)
  have h := abs_log_le_four h2 h3
  rw [Real.log_mul (hpos a).ne' (hpos b).ne',← hab,← ha,← ha] at h
  refine le_trans ?_ ((h.trans (mul_le_mul_of_nonneg_left (hc.legs hg a b)
    (by norm_num))).trans_eq (by ring))
  apply le_of_eq
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
