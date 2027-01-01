module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extending the upper integration radius costs one logarithmic
allowance per occurrence. No common cap is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open MeasureTheory Set Metric
open Atlas (area)
open Atlas.Gap
variable {g : Graph} {r s h : ℝ}

theorem upper_ball {z : Atlas.Space} (hz : ‖z‖ = 1) (hr : 0 < r) :
    area.real (ball z r) ≤ outerCost*r^3 := by
  have hs : ball z r ⊆ cover (fun _ : Unit => z) (fun _ => r) r :=
    fun _ hy => mem_iUnion.mpr ⟨(),le_rfl,hy⟩
  exact (measureReal_mono hs).trans (mass_upper hz (fun _ => (dist_self _).trans_le hr.le) hr)

theorem upper_mass (g : Graph) (hr : 0 < r) :
    mass g.point g.initialScale r ≤ g.word.1 * outerCost * r^3 := by
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun i _ =>
    (measureReal_mono (show {z | g.initialScale i ≤ r ∧ z ∈ ball (g.point i) r} ⊆
      ball (g.point i) r from fun _ h => h.2)).trans (upper_ball (g.norm_point i) hr))).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem horizon (g : Graph) (hs : 0 < s) (hh : 1 ≤ h) :
    g.gap (h*s) ≤ g.gap s + g.word.1*outerCost*Real.log h := by
  have hd := le_mul_of_one_le_left hs.le hh
  have hf := Atlas.Gap.integrable g.initial_pos g.point (h*s)
  have hg : IntegrableOn (fun r : ℝ => r⁻¹) (Ioc s (h*s)) :=
    ((continuousOn_id.inv₀ fun r (hr : r ∈ Icc s (h*s)) =>
      (hs.trans_le hr.1).ne').integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have he : Real.log h = ∫ r in Ioc s (h*s), r⁻¹ ∂volume := by
    rw [← intervalIntegral.integral_of_le hd,integral_inv_of_pos hs (hs.trans_le hd),
      mul_div_cancel_right₀ _ hs.ne']
  unfold Graph.gap total
  rw [← Ioc_union_Ioc_eq_Ioc hs.le hd,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hd))
    (hf.mono_set (Ioc_subset_Ioc_left hs.le)),he,← integral_const_mul]
  refine add_le_add le_rfl (setIntegral_mono_on (hf.mono_set (Ioc_subset_Ioc_left hs.le))
    (hg.const_mul _) measurableSet_Ioc ?_)
  intro r hr
  have hr' := hs.trans hr.1
  rw [density,div_le_iff₀ (by positivity)]
  exact (upper_mass g hr').trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Separate the exterior chart allowance from the price per
occurrence and the arbitrarily small common gap exponent. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

open Real (log)
open Atlas.Gap (outerCost)
variable {V ε T₀ : ℝ}

def routeTail (K : ℝ) := 8*unitVolume*log (16*K*(2*(16*K)+1))

def surface (K : ℝ) := inflation (16*K) + 2048*(16*K)^3

def itemCost (F : Frame κ) (K M C H P a δ ε T : ℝ) :=
  (1+2/ε)*enough F K M C H P a δ*exp (charge K δ*outerCost*log T)

def farCost (K P δ V : ℝ) :=
  P*exp (δ*((16*K)^3*(V+routeTail K)))

omit [Fintype κ] in
theorem simplify (F : Frame κ) (K M C H P a δ ε T V Y : ℝ) (n m : ℕ) :
    ((1+2/ε)^n * exp (ε*m)) *
      ((enough F K M C H P a δ^n * a^m * exp (charge K δ*(Y+n*outerCost*log T))) *
        (P*exp (δ*((16*K)^3*((2048*Y+V)+routeTail K))))) =
    farCost K P δ V * itemCost F K M C H P a δ ε T ^ n * a^m *
      exp (ε*m+δ*surface K*Y) := by
  unfold farCost itemCost surface charge
  rw [mul_pow (_*_) (exp _) n,mul_pow (_+_) (enough F K M C H P a δ) n,← Real.exp_natCast_mul]
  have he : exp (δ*inflation (16*K)*(Y+n*outerCost*log T)) *
      exp (δ*((16*K)^3*((2048*Y+V)+routeTail K))) * exp (ε*m) =
      exp (δ*((16*K)^3*(V+routeTail K))) *
      exp (n*(δ*inflation (16*K)*outerCost*log T)) *
      exp (ε*m+δ*(inflation (16*K)+2048*(16*K)^3)*Y) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = P*(1+2/ε)^n * enough F K M C H P a δ^n * a^m *
        (exp (δ*inflation (16*K)*(Y+n*outerCost*log T)) *
          exp (δ*((16*K)^3*((2048*Y+V)+routeTail K))) * exp (ε*m)) := by ring
    _ = _ := by rw [he]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! The Euclidean estimate at one chosen chart implies the full
mixed estimate at the original scale, including the finite extension
needed by all the native diagrams. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

open Real (log)
open Atlas.Gap (outerCost)
variable {V ε T₀ : ℝ} [NormedSpace ℝ E]

local notation "Amt" => enough F K M C H P a δ
local notation "Inv" => Cost b L D F χ w K C H M a P δ
local notation "Final" => farCost K P δ V * itemCost F K M C H P a δ ε T₀ ^ (Sigma.fst g.word) *
  a^count (Sigma.snd g.word) * exp (ε*count (Sigma.snd g.word) + δ*surface K*g.gap s)

set_option maxHeartbeats 1000000 in
theorem upper_price (h : Setup g w F d) (hm : Domain g F d (16*K) (T₀*s))
    (c : Inv) (hs : 0 < s) (ht : 1 ≤ T₀) (hε : 0 < ε)
    (hv : gaps (g.place w).2 (breadth F.ratio.val (g.place w).2) ≤ 2048*g.gap s + V) :
    ‖χ (g.value w b L D F)‖ ≤ Final := by
  have hh : ∀ v, Route F.ratio.val (16*K) (g.place w) v →
      gaps v.2 (breadth F.ratio.val v.2) ≤
        (16*K)^3*((2048*g.gap s + V)+routeTail K) := by
    intro v hy
    exact (hy.gap c.large F.ratio_ge).trans (mul_le_mul_of_nonneg_left
      (add_le_add hv le_rfl) (pow_nonneg (zero_le_one.trans c.large) _))
  rw [← simplify]
  have hc := zero_lt_one.trans_le (c.rate.large.trans c.base)
  have ha := c.rate.positive
  have hp := c.pos
  refine (price b L D h hm c hε hh).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (horizon g hs ht) c.nonneg))
        ?_) ?_) ?_) <;> positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
