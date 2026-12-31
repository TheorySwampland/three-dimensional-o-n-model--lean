module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Area

/-! The Euclidean radius of a centred chart cap is explicit. This gives both an upper bound and a Lipschitz estimate on the small radii used in the gap integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

def projected (r : ℝ) := 2*r / Real.sqrt (4-r^2)

theorem projected_nonneg (hr : 0 ≤ r) : 0 ≤ projected r := by
  unfold projected
  positivity

theorem chart_distance (hz : ‖z‖ = 1) (x : Point 2) :
    dist (chart z x) z ^ 2 = unit x * radius x ^ 2 := by
  have h₀ : unit 0 = 1 := by norm_num [unit,radius]
  have he := chart_dist z x 0
  rw [chart_zero hz,h₀,mul_one,sub_zero] at he
  rw [he,mul_pow,Real.sq_sqrt (unit_pos _).le]

theorem projected_ball (hz : ‖z‖ = 1) (hr : 0 ≤ r) (hr' : r < 2) (x : Point 2) :
    chart z x ∈ ball z r ↔ radius x < projected r := by
  have hp : 0 < 4-r^2 := by nlinarith
  have hx : 0 ≤ radius x := Real.sqrt_nonneg _
  rw [mem_ball,← sq_lt_sq₀ dist_nonneg hr,chart_distance hz,unit,div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity),projected,lt_div_iff₀ (by positivity),
    ← sq_lt_sq₀ (by positivity : 0 ≤ radius x * Real.sqrt (4-r^2)) (by positivity),mul_pow,Real.sq_sqrt hp.le]
  constructor <;> intro h <;> linarith only [h]

theorem lower_sqrt (hr : 0 ≤ r) (hr' : r ≤ 1) : 1 ≤ Real.sqrt (4-r^2) :=
  Real.one_le_sqrt.mpr (by nlinarith)

theorem projected_le (hr : 0 ≤ r) (hr' : r ≤ 1) : projected r ≤ 2*r :=
  div_le_self (by positivity) (lower_sqrt hr hr')

theorem projected_mono (hs : 0 ≤ s) (h : s ≤ r) (hr : r ≤ 1) : projected s ≤ projected r := by
  exact div_le_div₀ (by linarith only [hs,h]) (by linarith only [h])
    (one_pos.trans_le (lower_sqrt (hs.trans h) hr))
    (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hs h 2) _))

theorem projected_sub (hs : 0 ≤ s) (h : s ≤ r) (hr : r ≤ 1) :
    projected r - projected s ≤ 4*(r-s) := by
  let a := Real.sqrt (4-s^2)
  let b := Real.sqrt (4-r^2)
  have ha : 1 ≤ a := lower_sqrt hs (h.trans hr)
  have hb : 1 ≤ b := lower_sqrt (hs.trans h) hr
  have ha' : 0 < a := one_pos.trans_le ha
  have hb' : 0 < b := one_pos.trans_le hb
  have hh : a-b ≤ r-s := by
    have he : (a-b)*(a+b) = (r-s)*(r+s) := by
      unfold a b
      rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by nlinarith),Real.sq_sqrt (by nlinarith)]
      ring
    apply le_of_mul_le_mul_right _ (add_pos ha' hb')
    exact he.trans_le (mul_le_mul_of_nonneg_left (by linarith only [ha,hb,hr,h])
      (sub_nonneg.mpr h))
  change 2*r/b - 2*s/a ≤ _
  rw [div_sub_div _ _ hb'.ne' ha'.ne',div_le_iff₀ (mul_pos hb' ha')]
  have h₁ : a ≤ b*a := le_mul_of_one_le_left ha'.le hb
  have h₂ : s ≤ b*a := (h.trans hr).trans (ha.trans h₁)
  linarith only [mul_le_mul_of_nonneg_left hh hs,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
