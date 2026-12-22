module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Drop

/-! Compare the variance and the ordinary escape price to the actual magnetic box sum, with constants uniform over the outer records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin

open Filter MeasureTheory Threshold Bridge
open Bridge.Prediction (observedSites mem_observedSites region mem_region)
open Bridge.Chain (flat mag probe damage family)
open Bridge.Chain.Projection (shortage)
open Relative (points duration duration_pos)
open Relative.Probe (frame frame_span lifted_points frame_outside frame_inside points_in points_total)
open Critical (Spacing)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState freeLaw)
open scoped Topology ENNReal Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {a b : ↥Λ} {o z x y : Site}
    {i j d k n L R : ℕ} {ρ c C γ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Bridge.Prediction (Shrink)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open Height.Local (outerRecord Intact)
variable {B m : ℕ}
local notation "D₀" => observedSites Λ (frame o i)

def ceiling := slidingConstant * 32^5
def escape := 12 * 32^6 * pointDecayConstant * slidingConstant

theorem ceiling_pos : 0 < ceiling := by
  unfold ceiling
  exact mul_pos slidingConstant_pos (by norm_num)

theorem escape_pos : 0 < escape := by
  unfold escape
  exact mul_pos (mul_pos (by norm_num) pointDecayConstant_pos) slidingConstant_pos

theorem card (h : points D = frame o i) : (D.card:ℝ) = 32^3 * (↑(2^i:ℕ):ℝ)^3 := by
  rw [← Relative.Probe.points_card,h,frame,Relative.block,Encounter.cube_card,pow_add]
  push_cast
  ring

theorem mag_upper (hν : IsFreeBoundaryState betaChi ν)
    (h : frame o i ⊆ Λ) (hq : q ≤ 1) : mag G q D₀ ≤ ceiling * bulk ν i := by
  have he (a : ↥Λ) (ha : a ∈ D₀) : Chain.row G q a D₀ ≤
      slidingConstant * 32^2 * boxSum ν (2^i) :=
    Relative.Probe.frame_row hν hq ((mem_observedSites ..).mp ha)
  refine (Finset.sum_le_sum he).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,card (lifted_points h),ceiling,bulk]
  ring

theorem lower (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, outerRecord ν i →
      ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D : Finset ↥Λ} {o : Site},
        points D = frame o i → Relative.Pristine ν q D →
        c * bulk ν i ≤ mag (freeGraph betaChi_pos.le Λ) q D := by
  obtain ⟨d,hd,he⟩ := axial_lower_record hν (3*32)
  refine ⟨(d/2)*32^6,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with v hv hr Ω r T x hT hp
  have hl := he v hv hr
  rw [← boxDensity_dyadic,boxDensity,Nat.mul_assoc] at hl
  have hu (a : ↥Ω) (ha : a ∈ T) (b : ↥Ω) (hb : b ∈ T) :
      d * (boxSum ν (2^v) / (↑(2^v:ℕ):ℝ)^3) / 2 ≤
        response (freeGraph betaChi_pos.le Ω) r a b := by
    have hab := frame_span (o := x) (i := v)
      (show b.val ∈ frame x v from hT ▸ (points_in _).mpr hb)
      (show a.val ∈ frame x v from hT ▸ (points_in _).mpr ha)
    exact (div_le_div_of_nonneg_right
      (hl.trans (Charge.twoPoint_axis_le hν (Charge.Cube.l1_le hab))) zero_le_two).trans
      (hp.lower a ha b hb)
  refine le_trans ?_ (Finset.sum_le_sum fun a ha => Finset.sum_le_sum (hu a ha))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul,card hT,bulk]
  field_simp
  exact le_rfl

theorem price (hν : IsFreeBoundaryState betaChi ν) (h : points D = frame o i)
    (hm : 0 < m) :
    (D.card:ℝ)^2 * (12 * axial ν (m * 2^i)) ≤ (escape / (m:ℝ)) * bulk ν i := by
  have he := Threshold.Cone.axial_multiple_upper hν (by positivity : 0 < (2:ℕ)^i) hm
  rw [card h]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 12))
    (sq_nonneg _)).trans_eq ?_
  rw [bulk,escape]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin
end
