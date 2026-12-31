module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Sector.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From local angular costs to the actual integrated arm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector

open Real Set Filter MeasureTheory
open Latitude (widths belt)
open Refined.Stack (Bound)
open scoped ENNReal Topology

variable {u a U s t β K D B σ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ≥0∞}

open Bow.Fan (Chart Sweep Wide width ArcPrice radialSize)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Stack (stage stage_open stage_mono stage_first stage_last stage_sub
  probe probe_open last_bounded aperture)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {θ C b h : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}

def path (G : Ground H) (x : H) (θ : ℝ) (g : Chart) (b U s t r : ℝ) :=
  let M := Table.net G (θ,r)
  chargeAt x (M (stage g r b U s)) (M (stage g r b U t)) (M (probe g r b U))

theorem traversal (v : Vacuum x) (w : Seamless (planeNet G.net))
    (hs : Sweep C β X Y g) (hw : Wide θ g) (ht : θ ∈ belt) (hb : 0 < b)
    (U : ℝ) : Traversal (path G x θ g b U) := by
  intro i j k hi hij hjk hk r hr
  have h := Stack.sites hs hw hr
  have hm : Seamless (Table.net G (θ,r)) := w.placed (orbit_pos (z := (θ,r)) ⟨ht,hr⟩)
  have hu := stage_mono h hb U
  have hJ : j ∈ Icc 0 π := ⟨hi.trans hij,hjk.trans hk⟩
  have h₁ := hu (show i ∈ Icc 0 π from ⟨hi,hij.trans hJ.2⟩) hJ hij
  have h₂ := hu hJ (show k ∈ Icc 0 π from ⟨hJ.1.trans hjk,hk⟩) hjk
  exact (Strong.Opening.chain v (hm.planar.matrix _ (probe_open g r b U)
    (Metric.isBounded_ball.subset sdiff_subset)) (hm.planar.isotone h₁) (hm.planar.isotone h₂)
      (hm.planar.locality (disjoint_left.mpr fun z hz hu =>
        hu.2 (subset_closure (stage_sub g r b U k hz))))).le

def Prices (G : Ground H) (x : H) :=
  ∀ C : ℝ, 1 ≤ C → ∃ K ≥ (10^28:ℝ), ∃ D > (0:ℝ), ∃ σ > (0:ℝ),
    ∀ β U : ℝ, 0 < β → U ∈ Ioc (0:ℝ) (1/1000) → 10^42*K^3*β ≤ U →
    ∀ θ ∈ belt, ∀ X Y g, Sweep C β X Y g → Wide θ g →
    (∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000) →
      Cuts K D σ β U (path G x θ g (aperture C β) U)

theorem full_arc (v : Vacuum x) (w : Seamless (planeNet G.net))
    (hs : Sweep C β X Y g) (hw : Wide θ g) (ht : θ ∈ belt)
    (hK : 10^28 ≤ K) (hD : 0 < D) (hβ : 0 < β) (hσ : 0 < σ)
    (hC : 0 < C) (hh : C*β ≤ 1/100)
    (hU : h/8 ∈ Ioc (0:ℝ) (1/1000)) (hi : 10^42*K^3*β ≤ h/8)
    (hc : Cuts K D σ β (h/8) (path G x θ g (aperture C β) (h/8))) :
    Bound (2*multiplier (σ/2)*(scalePay K D σ * β^(1+σ/2))*(π/2)^(σ/2))
      (fun r => Slice.arm (Table.net G (θ,r)) x (Edge.cut C h g X r) (Edge.cut C h g Y r)) := by
  have hb : 0 < aperture C β := by unfold aperture; positivity
  have hp := sum hK hD hβ hσ ⟨hU.1,by linarith only [hU.2,pi_gt_three]⟩ hi
    (traversal v w hs hw ht hb _) hc
  refine hp.le le_rfl fun r hr => ?_
  have hv := Stack.sites hs hw hr
  rw [path,stage_first hv hb,stage_last hv hb]
  exact Stack.clipped v (w.placed (orbit_pos (z := (θ,r)) ⟨ht,hr⟩))
    hs hw hC hβ hh (by linarith only [hU.1]) hr

theorem aperture_small (hK : 10^28 ≤ K) (hC : 0 < C) {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε > (0:ℝ), ∀ β ∈ Ioc (0:ℝ) ε, C*β ≤ 1/100 ∧
      Bow.Fan.width m β/8 ∈ Ioc (0:ℝ) (1/1000) ∧ 10^42*K^3*β ≤ Bow.Fan.width m β/8 := by
  have hi : 1 < (m:ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hk : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have h₀ : 0 < 1/(m:ℝ) := by positivity
  have h₁ : 0 < 1-1/(m:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hi)
  have hx : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha := hx.rpow_const_nhds_zero h₀
  have hb := hx.rpow_const_nhds_zero h₁
  have hc := ((ha.eventually_le_const
    (show 0 < 1/(8*(10^42*K^3)) by positivity)).and
      (hb.eventually_le_const (by norm_num : (0:ℝ) < 8/1000))).and
    (hx.eventually_le_const (show 0 < 1/100/C by positivity))
  obtain ⟨b,hb,hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  change 0 < b at hb
  refine ⟨b/2,half_pos hb,fun β hβ => ?_⟩
  obtain ⟨⟨h₂,h₃⟩,h₄⟩ := hc (show β ∈ Ioo 0 b from ⟨hβ.1,by linarith only [hβ.2,hb]⟩)
  have he := hβ.1
  unfold Bow.Fan.width
  refine ⟨(le_div_iff₀' hC).mp h₄,⟨by positivity,by linarith only [h₃]⟩,?_⟩
  have h₅ := (le_div_iff₀' (show 0 < 8*(10^42*K^3) by positivity)).mp h₂
  rw [Real.rpow_sub he,Real.rpow_one,le_div_iff₀ (by norm_num : (0:ℝ)<8),
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₅ he.le]

theorem arcPrice (v : Vacuum x) (w : Seamless (planeNet G.net))
    (hp : Prices G x) (τ : ℝ × ℝ → ℝ) : ArcPrice G x τ := by
  intro C hC
  obtain ⟨K,hK,D,hD,σ,hσ,h⟩ := hp C hC
  have hk : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have h₁ := zero_lt_one.trans_le (multiplier_pos (half_pos hσ))
  have h₂ := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨ε,hε,he⟩ := aperture_small hK h₂ hm
  refine ⟨2*multiplier (σ/2)*scalePay K D σ*(π/2)^(σ/2),
    by unfold scalePay factor; positivity,σ/2,half_pos hσ,ε,hε,?_⟩
  intro β hβ θ ht X Y g hs hw hu
  dsimp only
  intro _
  obtain ⟨h₃,h₄,h₅⟩ := he _ hβ
  obtain ⟨p,hp,hp',hh⟩ := full_arc v w hs hw ht hK hD hβ.1 hσ h₂ h₃ h₄ h₅
    (h _ _ hβ.1 h₄ h₅ _ ht _ _ _ hs hw hu)
  refine ⟨p,hp,hp'.trans_eq (by ring),?_⟩
  filter_upwards [hh] with r hr
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hr.2).trans_eq (ENNReal.toReal_ofReal hr.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector
