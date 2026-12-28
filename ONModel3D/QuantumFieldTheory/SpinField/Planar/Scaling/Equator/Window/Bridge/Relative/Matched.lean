module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Correlation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A high moment under the physical magnetic law is controlled
by one finite channel with the same Gaussian labels. The exact pins
may include every site needed by the old magnetic trials. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Ramp.Budget.Trial.Substitute (Frame Screen)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord coord_cont)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.Posterior.Precision (abs_mean)

variable {Λ S : Finset Site} {K : Type} [Fintype K] {B : Bridge.Channel ↥Λ K}
    (l : Layout B X D) (σ : SpinConfiguration 2) (i : Fin 2) (x : ↥Λ)

local notation "μ" => volumeLaw betaChi Λ 0 σ
local notation "λ₀" => Magnetic.law μ X A
local notation "G" => freeGraph betaChi_pos.le Λ

include l in
theorem matched_aux {k : ℕ} (hk : Even (k+1))
    (hν : ResamplesWindow betaChi U μ) (hu : S ⊆ U) (hs : S ⊆ Λ) (hj : J ⊆ S)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ S)
    (hx : x.val ∈ U) :
    (∫ p, forecast μ X U J D A (coord i x.val) p ^ (k+1) ∂λ₀) ≤
      2^(k+1) * B.estimate G (observedSites Λ S) (coord i x) (k+1) := by
  let F := coord i x.val
  let m := forecast μ X U J D A F
  let w := projected l S i x
  have hc : Continuous F := coord_cont i x.val
  have hA (j) (h : j ∈ A) := (ha j h).trans hu
  have hl : DependsOn F (U : Set Site) := by
    intro a b h
    exact congrArg (fun z : Spin 2 => z.val i) (h x.val hx)
  have hm : Measurable m := measurable_forecast _ _ _ _ _ _ hc.measurable
  have hb (p) : |m p| ≤ 1 := abs_mean _ (Bridge.Channel.coord_bound i x.val)
  have hk' (p) : |m p ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb p)
  have hp (y b) : Continuous fun ξ => m ((ξ,y),b) ^ k :=
    (Magnetic.continuous_state_mean μ X U J D A ((σ,y),b) hc).pow _
  have ho : On S D A (fun p => m p ^ k) := by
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
  have hu' : Integrable (fun p : Sample => w p.1^(k+1)) λ₀ :=
    Integrable.of_bound ((hw.comp measurable_fst).pow_const _).aestronglyMeasurable
      1 (.of_forall fun p => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hw' _))
  have ht := integral_mono (hi.const_mul 2) (hm'.add (hu'.const_mul (2^(k+1))))
    (fun p => clip hk (m p) (w p.1))
  rw [integral_const_mul,integral_add' hm' (hu'.const_mul _),integral_const_mul] at ht
  have hp' : (∫ p : Sample, w p.1^(k+1) ∂λ₀) = B.estimate G (observedSites Λ S) (coord i x)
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

include l in
theorem matched {k : ℕ} (hk : Even k) (hk' : 0 < k)
    (hν : ResamplesWindow betaChi U μ) (hu : S ⊆ U) (hs : S ⊆ Λ) (hj : J ⊆ S)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ S)
    (hx : x.val ∈ U) :
    (∫ p, forecast μ X U J D A (coord i x.val) p ^ k ∂λ₀) ≤
      2^k * B.estimate G (observedSites Λ S) (coord i x) k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
  exact matched_aux l σ i x hk hν hu hs hj hd ha hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
