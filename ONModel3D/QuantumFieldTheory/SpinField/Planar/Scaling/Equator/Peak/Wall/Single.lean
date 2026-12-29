module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic

/-! # Detection at one fixed physical fraction

The support shrinks inside the starting box. Reflection positivity
then lets a single mirror pay for the entire intermediate interval.
The time and the fraction are chosen before passing to a subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β ν r K : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}

open Displacement (inBox_bounded mirror_antitone)

/-- A prediction at the original free wall and one reflected reading
control the full signal at the terminal scale. -/
theorem Table.single (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (D : Transfer μ)
    (hβ : 0 < β) (hβξ : β < ξ) (hr : r ∈ Ioc (0:ℝ) (1/4)) :
    ∀ᶠ t in atTop, ∀ (ν a : ℝ), 0 < ν → ν ≤ 1 →
      exponential (signal V) t₀ ν t ≤ 2 * a → error β t ≤ a →
      signal V t ≤ Wall.factor D T * r ^ 3 * a +
        T.A * D.D * Shell.mirror μ (T.X t) (2 * initial r t) := by
  have hr₀ := hr.1
  have hA := T.pos
  have hD := D.pos
  filter_upwards [peak_price h.alpha h.kappa hβ hβξ h.unit h.room
    h.compare h.bounded h.cap hr₀ hr.2,T.bounded,T.localize r hr₀,T.read,
    (tendsto_initial hr₀).eventually D.estimate,tendsto_terminal.eventually_gt_atTop 0]
    with t hw hb hx hv he hn ν a hν hu hp ha
  let n := terminal t
  let m := initial r t
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : (m : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (mul_nonneg hr₀.le hn'.le)
  have hm' : 2 * m ≤ n := by
    have hh : 2 * (m : ℝ) ≤ n := by
      linarith only [hm, mul_le_mul_of_nonneg_right hr.2 hn'.le, hn']
    exact_mod_cast hh
  have ha' := (Speed.error_pos _ _).trans_le ha
  obtain ⟨j,hj⟩ := h.component t
  have hs : prediction (T.X t) m ≤ T.A * a / r ^ 5 := by
    rw [hj,h.factor]
    exact hw m le_rfl (by omega) ν a hν hu hp ha j
  have hi : (m : ℝ) ^ (8 : ℝ) * prediction (T.X t) m ≤
      (n : ℝ) ^ 8 * (T.A * a * r ^ 3) := by
    rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m : ℝ) ^ 8)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 8) (by positivity)).trans_eq ?_
    field_simp
  have hm₀ := Shell.mirror_nonneg μ (T.X t) (2 * m)
  have hT := he n hm' (T.X t) hb hx
    ((n : ℝ) ^ 8 * Shell.mirror μ (T.X t) (2 * m)) (by positivity) (by
      intro j hj hj'
      rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg j) (Nat.cast_le.mpr hj') 8)
        (mirror_antitone hμ (inBox_bounded μ hb hx) (by omega) hj)
        (Shell.mirror_nonneg ..) (by positivity))
  rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast] at hT
  have hh := hT.trans (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hD.le)
  apply le_of_mul_le_mul_left _ (pow_pos hn' 8)
  refine (mul_le_mul_of_nonneg_left hv (pow_pos hn' _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hh hA.le).trans_eq (by
    change _ = (n:ℝ)^8 * (Wall.factor D T * r^3 * a + T.A * D.D * Shell.mirror μ (T.X t) (2 * m))
    unfold Wall.factor
    ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
