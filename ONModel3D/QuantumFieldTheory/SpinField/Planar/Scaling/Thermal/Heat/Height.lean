module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Raw

/-! Normalize a separated single-bond chart by the actual external
expectation. The loss is at most two powers and is paid only once,
independently of any subsequent differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory Metric Set NonGaussian QFTInfra.Foundation
open Reheat (profile)

namespace Ball

theorem Chart.divide {z : Point 2} {R K c D : ℝ} {f g : Point 2 → ℝ}
    (h : Chart z R K f) (hR : 0 < R) (hc : 0 < c) (hD : K / c ≤ D)
    (hg : ∀ y ∈ closedBall z R, g y = f y / c) : Chart z R D g := by
  obtain ⟨F,hd,hm,hb,he⟩ := h
  refine ⟨fun w v => F w v / c,fun v hv => (hd v hv).div_const _,?_,?_,?_⟩
  · intro w hw
    simpa only [div_eq_mul_inv] using (hm w hw).mul_const ((c:ℂ)⁻¹)
  · intro w hw v hv
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le]
    exact (div_le_div_of_nonneg_right (hb w hw v hv) hc.le).trans hD
  · intro x hx v hv
    have hmem : z + (R*x) • v ∈ closedBall z R := by
      have hv' : ‖v‖ ≤ 1 := by simpa [Ball.unit,mem_closedBall] using hv
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg (mul_nonneg hR.le hx.1)]
      exact (mul_le_of_le_one_right (mul_nonneg hR.le hx.1) hv').trans
        (mul_le_of_le_one_right hR.le hx.2)
    change F x v / (c:ℂ) = _
    rw [hg _ hmem,he x hx v hv,Complex.ofReal_div]

end Ball

namespace Insertion

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t a b s : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond}

/-- External diameter at most b times the scale, heat insertion
at least a times the scale away from each external leg. -/
def separated (a b s : ℝ) (d : Kernel.Position) (z : Point 2) : Prop :=
  d.1 ≠ d.2 ∧ Critical.Interaction.radius (d.1-d.2) ≤ b*s ∧ a*s ≤ dist z d.1 ∧ a*s ≤ dist z d.2

def family (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (a b s : ℝ) :
    Set (Sensor.Observation h) := {x | separated a b s x.pair x.z}

/-- A fixed power is permitted in the unnormalized directional chart.
All distances and supports are specified in physical coordinates. -/
def Sections (E : SingleBond) (a b M : ℝ) : Prop :=
  ∃ c D : ℝ, 0 < c ∧ c < a ∧ 0 < D ∧ ∀ᶠ s : ℝ in atTop,
    ∀ d z, separated a b s d z → Ball.Chart z (c*s) (D * s ^ M) (pair E d)

theorem separated.off {d : Kernel.Position} {z y : Point 2} {c : ℝ}
    (hd : separated a b s d z) (hs : 0 < s) (hc : c < a)
    (hy : y ∈ closedBall z (c*s)) : y ∈ Sensor.off d := by
  have hx := mul_lt_mul_of_pos_right hc hs
  have ht : dist z y < a*s :=
    (dist_comm _ _).trans_lt ((mem_closedBall.mp hy).trans_lt hx)
  constructor
  · intro he
    rw [he] at ht
    exact ht.not_ge hd.2.2.1
  intro he
  rw [he] at ht
  exact ht.not_ge hd.2.2.2

theorem charts (he : Insertion h E) (hg : Relative (profile P)) (hb : 0 < b)
    {M : ℝ} (hw : Sections E a b M) : Sensor.Charts (family h a b) (M+2) := by
  obtain ⟨c,D,hc,hca,hD,hw⟩ := hw
  obtain ⟨k,hk,hg'⟩ := hg.denominator hb
  refine ⟨c,D/k,hc,by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop 1] with s hs hs' x hx
  change separated a b s x.pair x.z at hx
  have hpos := zero_lt_one.trans_le hs'
  have hr := radius_pos (sub_ne_zero.mpr x.distinct)
  have hh := hg' s _ hs' (div_pos hr hpos) ((div_le_iff₀ hpos).mpr hx.2.1)
  rw [mul_div_cancel₀ _ hpos.ne'] at hh
  refine (hs _ _ hx).divide (mul_pos hc hpos) (hg.positive _ hr) ?_
    (fun _ hy => he.density_eq x.distinct (hx.off hpos hca hy))
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hh).trans_eq ?_
  rw [Real.rpow_add hpos,Real.rpow_neg hpos.le]
  field_simp

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
