module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Local.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Costs for the local probe. The powers of the interpolation
length and moment cutoff are larger than those used in the rim
estimate to allow for the norm of a small mollifier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Critical Critical.Interaction Filter Real Set NonGaussian MeasureTheory
open Interpolate (scale error penalty)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m T s p q A D C σ f g : ι → ℝ}
    {a b c Δ κ K v : ℝ} {Q : FieldLaw 2}
    (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (hm : Tendsto m l atTop)

def step : ℝ := 1/10
def reach : ℝ := 95/100
def resolution : ℝ := -6
def gain : ℝ := 1/20

theorem Order.ratio (hf : Order l m a f) (hc : 0 < c)
    (hg : ∀ᶠ i in l, c*m i ^ b ≤ g i) :
    Order l m (a-b) (fun i => f i / g i) := by
  obtain ⟨B,hB,h⟩ := hf.div_radius b
  refine ⟨B/c,by positivity,?_⟩
  filter_upwards [h,hg] with i hi hj
  have h₀ := zero_lt_one.trans_le hi.1
  have h₁ : 0 < c*m i^b := by positivity
  refine ⟨hi.1,?_⟩
  rw [abs_div,abs_of_pos (h₁.trans_le hj)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) h₁ hj).trans ?_
  rw [div_mul_eq_mul_div,mul_comm c,← div_div,← abs_of_pos (rpow_pos_of_pos h₀ b),← abs_div]
  exact div_le_div_of_nonneg_right hi.2 hc.le

theorem Order.absolute (hf : Order l m a f) : Order l m a (fun i => |f i|) :=
  hf.mono (.of_forall fun i => (abs_abs (f i)).le)

include hm in
theorem probe_norm (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) :
    Order l m 5 (fun i => (m i ^ resolution)^(-Δ)) := by
  refine ((radius hm (resolution*(-Δ))).raise
    (show resolution*(-Δ) ≤ 5 by unfold resolution; linarith only [hΔ.2])).mono ?_
  filter_upwards [hm.eventually_gt_atTop 0] with i hi
  rw [rpow_mul hi.le]

include hm in
theorem observation (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hp : Order l m Δ (fun i => Band.pressure hu (T i))) :
    Order l m 5 (fun i => Local.observation hu (T i) (m i ^ resolution) * Response.scaleFactor) :=
  ((((const hm 1).raise (show (0:ℝ) ≤ 5 by norm_num)).add
    (hp.raise (by linarith only [hΔ.2]))).add ((probe_norm hm hΔ).right _)).right _

include hm in
theorem probe_error (hσ : Order l m 5 σ) :
    Order l m (-(3/2)) (fun i => error (Flux.unit*σ i) (m i ^ step) (m i ^ reach)) := by
  have hr := (radius hm step).div_radius reach
  refine (((hr.pow 8).left (Nat.factorial 8)).mul ((hσ.left Flux.unit).right 3)).raise ?_
  norm_num [step,reach]

include hm in
theorem probe_penalty (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hb : Order l m (Δ-89/100) A) (hσ : Order l m 5 σ) :
    Order l m (Δ-1-gain) (fun i =>
      penalty (A i) (Flux.unit*σ i) (m i ^ step) (m i ^ reach)) := by
  have he := probe_error hm hσ
  have hf := ((hb.right 6).add (he.raise (by linarith only [hΔ.1]))).left scale
  exact ((hb.mul ((const hm 6).div_radius reach)).raise
    (by unfold gain reach; linarith only)).add
    ((he.raise (by unfold gain; linarith only [hΔ.1])).add
      (((hf.left 6).div_square step).raise (by unfold gain step; linarith only)))

include hm in
theorem probe_loss (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : Order l m (2-Δ+1/10000) A) (hD : Order l m (1-Δ+2/10000) D)
    (hc : 0 < c) (ht : ∀ᶠ i in l, c*m i ^ (3-Δ) ≤ T i)
    (hp : Order l m Δ (fun i => Band.pressure hu (T i)))
    (hq : Order l m Δ (fun i => Band.pressure hu (2*T i))) :
    Order l m (Δ-1-gain) (fun i =>
      Local.loss hu (T i) (m i ^ resolution) (A i) (D i) (m i ^ step) (m i ^ reach)) := by
  have hr := radius hm step
  have hb := (((hr.mul hA).ratio hc ht).mul hq).raise
    (show step+(2-Δ+1/10000)-(3-Δ)+Δ ≤ Δ-89/100 by unfold step; linarith only)
  have hd := (((hr.mul hD).ratio hc ht).mul hq).raise
    (show step+(1-Δ+2/10000)-(3-Δ)+Δ ≤ Δ-1-gain by unfold step gain; linarith only)
  have hσ := observation hu hm hΔ hp
  have he := ((hd.right 6).add ((probe_error hm hσ).raise
    (by unfold gain; linarith only [hΔ.1]))).left scale
  exact ((probe_penalty hm hΔ hb hσ).left 2).add
    ((he.div_radius step).raise (by unfold step; linarith only))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
