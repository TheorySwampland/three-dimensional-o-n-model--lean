module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A high moment under the physical magnetic law is controlled by one
finite channel with the same Gaussian labels, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.Relative

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord coord_cont)

open Stress.Fixed.Construction.Posterior.Precision (abs_mean)

variable {Λ S : Finset Site} {K : Type} [Fintype K] {B : Bridge.Channel ↥Λ K}
    (l : Layout B X D) (σ : SpinConfiguration 2) (i : Fin 2) (x : ↥Λ)

local notation "μ" => volumeLaw β Λ 0 σ
local notation "λ₀" => Magnetic.law μ X A
local notation "G" => NonGaussian.Bridge.freeGraph (le_of_lt (coupling_pos β)) Λ

variable [Coupling β] in
include l in
theorem matched_aux {k : ℕ} (hk : Even (k+1))
    (hν : ResamplesWindow β U μ) (hu : S ⊆ U) (hs : S ⊆ Λ) (hj : J ⊆ S)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ S)
    (hx : x.val ∈ U) :
    (∫ p, forecast β μ X U J D A (NonGaussian.Bridge.Prediction.coord i x.val) p ^ (k+1) ∂λ₀) ≤
      2^(k+1) * B.estimate G (NonGaussian.Bridge.Prediction.observedSites Λ S) (NonGaussian.Bridge.Prediction.coord i x) (k+1) := by
  let F := NonGaussian.Bridge.Prediction.coord i x.val
  let m := forecast β μ X U J D A F
  let w := projected β l S i x
  have hc : Continuous F := NonGaussian.Bridge.Prediction.coord_cont i x.val
  have hA (j) (h : j ∈ A) := (ha j h).trans hu
  have hl : DependsOn F (U : Set Site) := by
    intro a b h
    exact congrArg (fun z : Spin 2 => z.val i) (h x.val hx)
  have hm : Measurable m := measurable_forecast _ _ _ _ _ _ hc.measurable
  have hb (p) : |m p| ≤ 1 := Stress.Fixed.Construction.Posterior.Precision.abs_mean _ (Bridge.Channel.coord_bound i x.val)
  have hk' (p) : |m p ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb p)
  have hp (y b) : Continuous fun ξ => m ((ξ,y),b) ^ k :=
    (Ramp.Budget.Trial.Magnetic.continuous_state_mean μ X U J D A ((σ,y),b) hc).pow _
  have ho : Magnetic.On S D A (fun p => m p ^ k) := by
    intro p q h₁ h₂ h₃
    exact congrArg (· ^ k) (forecast_on μ X J hd hA hc.measurable hl p q
      (fun j h => h₁ j (hj h)) h₂ h₃)
  have he := (correlation X hν (hj.trans hu) hd hA hc hl
    (Bridge.Channel.coord_bound i x.val) k).trans
    (signed_test l σ i x hs ha (hm.pow_const k) hk' hp ho)
  have hw : Measurable w := projected_measurable ..
  have hw' (p) : |w p| ≤ 1 := projected_bound ..
  have hi : Integrable (fun p => m p^k * w p.1) λ₀ :=
    Integrable.of_bound ((hm.pow_const k).mul (hw.comp measurable_fst)).aestronglyMeasurable
      1 (.of_forall fun p => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hw' _)).trans (hk' _))
  have hm' : Integrable (fun p => m p^(k+1)) λ₀ :=
    integrable_forecast _ _ _ _ _ _ hc _
  have hu' : Integrable (fun p : Magnetic.Sample => w p.1^(k+1)) λ₀ :=
    Integrable.of_bound ((hw.comp measurable_fst).pow_const _).aestronglyMeasurable
      1 (.of_forall fun p => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hw' _))
  have ht := integral_mono (hi.const_mul 2) (hm'.add (hu'.const_mul (2^(k+1))))
    (fun p => clip hk (m p) (w p.1))
  rw [integral_const_mul,integral_add' hm' (hu'.const_mul _),integral_const_mul] at ht
  have hp' : (∫ p : Magnetic.Sample, w p.1^(k+1) ∂λ₀) = B.estimate G (NonGaussian.Bridge.Prediction.observedSites Λ S) (NonGaussian.Bridge.Prediction.coord i x)
      (k+1) := by
    rw [← projected_estimate l σ S i x]
    have h := integral_map (f := fun p => w p ^ (k+1))
      (Magnetic.marginal μ X A).aemeasurable (hw.pow_const _).aestronglyMeasurable
    rw [(Magnetic.marginal μ X A).map_eq] at h
    exact h.symm
  change (∫ p, m p^(k+1) ∂λ₀) = ∫ p, m p^k * w p.1 ∂λ₀ at he
  rw [← he,hp'] at ht
  change (∫ p, m p^(k+1) ∂λ₀) ≤ _
  linarith only [ht]

variable [Coupling β] in
include l in
theorem matched {k : ℕ} (hk : Even k) (hk' : 0 < k)
    (hν : ResamplesWindow β U μ) (hu : S ⊆ U) (hs : S ⊆ Λ) (hj : J ⊆ S)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ S)
    (hx : x.val ∈ U) :
    (∫ p, forecast β μ X U J D A (NonGaussian.Bridge.Prediction.coord i x.val) p ^ k ∂λ₀) ≤
      2^k * B.estimate G (NonGaussian.Bridge.Prediction.observedSites Λ S) (NonGaussian.Bridge.Prediction.coord i x) k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
  exact matched_aux l σ i x hk hν hu hs hj hd ha hx

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont observedSites mem_observedSites)

open Ramp Ramp.Budget.Trial

variable (β) in
def Pointwise (ν : Ramp.Channel.State) (p : ℕ) (K : ℝ) : Prop :=
  ∀ {R : ℕ} {Λ U J : Finset Site} {D : Finset White.Tag} {A : Finset Magnetic.Tag}
    {X Z : ℝ} (σ : SpinConfiguration 2) (x : Site) (i : Fin 2),
    let μ := volumeLaw β Λ 0 σ
    (R:ℝ) * Thermal.m β ≤ 1 →
    ResamplesWindow β U μ → U ⊆ Λ → J ⊆ U →
    (∀ j ∈ D, j.1 ∈ U) → (∀ j ∈ A, j.2.1 ⊆ U) →
    0 < X → Z/X ≤ 1 / NonGaussian.boxSum ν R → Limited D (Z+Z) →
    move x (box (R+1)) ⊆ U →
    Disjoint J (move x (box R)) →
    (∀ j ∈ A, Disjoint j.2.1 (move x (box R))) →
    (∫ z, forecast β μ X U J D A (NonGaussian.Bridge.Prediction.coord i x) z ^ (2*p) ∂Magnetic.law μ X A) ≤
      K * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)^p

variable [Coupling β] in
theorem pointwise {ν : Ramp.Channel.State} {p : ℕ} {K : ℝ} (hp : 0 < p)
    (w : High.Bound β ν 1 p K) : Pointwise β ν p (2^(2*p) * K) := by
  intro R Λ U J D A X Z σ x i μ hmass hμ hu hj hd ha hx hz hv hc hs ht
  let S := U \ move x (box R)
  have hS : S ⊆ U := sdiff_subset
  have hJ : J ⊆ S := fun _ hi => mem_sdiff.mpr ⟨hj hi,disjoint_left.mp hs hi⟩
  have hA (j) (hj' : j ∈ A) : j.2.1 ⊆ S :=
    fun _ hi => mem_sdiff.mpr ⟨ha j hj' hi,disjoint_left.mp (ht j hj') hi⟩
  have h₀ : x ∈ U := hc (in_cube.mpr (by rw [dist_self]; positivity))
  let x' : ↥Λ := ⟨x,hu h₀⟩
  have hD (j) (hj' : j ∈ D) := hu (hd j hj')
  let B := Bridge.table D X hD
  let T := NonGaussian.Bridge.Prediction.observedSites Λ S
  have hh (y : ↥Λ) (hy : y ∈ T) : y.val ∉ move x'.val (box R) :=
    (mem_sdiff.mp ((NonGaussian.Bridge.Prediction.mem_observedSites ..).mp hy : y.val ∈ S)).2
  have hprice (z) : B.price z ≤ 4*1 / NonGaussian.boxSum ν R := by
    refine (table_price hD hx hv z).trans ?_
    rw [add_div,mul_div_assoc]
    linarith only [hz]
  have he : Even (2*p) := ⟨p,two_mul p⟩
  have hb := B.estimate_bound (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) T he (NonGaussian.Bridge.Prediction.coord_cont i x')
    (Bridge.Channel.coord_bound i x') (fun ξ => w B T ξ (x := x') hmass (hc.trans hu) hh
      (fun _ => Real.sqrt_nonneg _) hprice i)
  rw [mul_assoc]
  exact (matched (Layout.of_table D X hD) σ i x' he (by positivity)
    hμ hS (hS.trans hu) hJ hd hA h₀).trans (mul_le_mul_of_nonneg_left hb (by positivity))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative
end
