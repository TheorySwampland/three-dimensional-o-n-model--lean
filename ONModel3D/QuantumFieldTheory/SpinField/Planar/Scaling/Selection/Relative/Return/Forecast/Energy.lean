module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Center
import Mathlib.Tactic.Linarith

/-! The same conditional information controls the squared norm
gain and the signed cross-covariance in the finite-volume estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Magnetic (Sample On)
open Equator.Window.Bridge.Relative (forecast measurable_forecast forecast_on)
open Equator.Window.Ramp.Shell.Fisher (replaceState measurable_replaceState sample_integral)
open Stress.Fixed.Construction.Posterior.Precision (abs_mean)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Q : Finset Site} {D : Finset White.Tag}
    {f g : Ramp.Channel.Field → ℝ} {m : Sample → ℝ}

local notation "μ" => Magnetic.law ν X ∅
local notation "readout" => forecast ν X U J D ∅

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (integral_mul_sq_le)

theorem gain (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hp : P ⊆ U) (hq : Q ⊆ U \ (J ∪ P)) (hd : ∀ i ∈ D, i.1 ∈ U)
    (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ 1)
    (hl : DependsOn f ((J ∪ Q : Finset Site) : Set Site)) :
    (∫ p, forecast ν X U (J ∪ P) D ∅ f p ^ 2 ∂μ) - (∫ p, readout f p ^ 2 ∂μ) ≤
      2 * cmi (White.H ν X) (truth P) (White.labels J D) (truth Q) := by
  let a := readout f
  let b := forecast ν X U (J ∪ P) D ∅ f
  have he := paid (X := X) hν hj hp hq hd hf hb hl
  have hU := hl.mono (Finset.coe_subset.mpr (union_subset hj (hq.trans sdiff_subset)))
  have ha : Bounded a := bounded _ _ _ _ _ hf hb
  have hB : Bounded b := bounded _ _ _ _ _ hf hb
  have ho : On J D ∅ a := forecast_on ν X J hd (by simp) hf hU
  have hi : On (J ∪ P) D ∅ a :=
    fun p q hu => ho p q (fun i hit => hu i (mem_union_left _ hit))
  have hm : (∫ p, a p * b p ∂μ) = ∫ p, a p * a p ∂μ :=
    (project hν (union_subset hj hp) hd hf hU hb ha hi).symm.trans
      (project hν hj hd hf hU hb ha ho)
  have hs (p) : (b p - a p)^2 = b p^2 + a p^2 - 2*(a p*b p) := by ring
  have hs' : (∫ p, (b p - a p)^2 ∂μ) = (∫ p, b p^2 ∂μ) - ∫ p, a p^2 ∂μ := by
    simp_rw [hs]
    have hm₁ := (hB.pow 2).integrable μ
    have hm₂ := (ha.pow 2).integrable μ
    erw [integral_sub (hm₁.add hm₂) (((ha.mul hB).integrable μ).const_mul 2),
      integral_add hm₁ hm₂,integral_const_mul,hm]
    simp only [sq]
    ring
  exact hs'.symm.trans_le he

theorem residual (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hp : P ⊆ U) (hq : Q ⊆ U \ (J ∪ P)) (hd : ∀ i ∈ D, i.1 ∈ U)
    (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ 1)
    (hl : DependsOn f ((J ∪ Q : Finset Site) : Set Site))
    (hg : Measurable g) (hg' : ∀ σ, |g σ| ≤ 1)
    (hr : DependsOn g ((J ∪ P : Finset Site) : Set Site)) {T : ℝ} (hT : 0 ≤ T)
    (he : 2 * cmi (White.H ν X) (truth P) (White.labels J D) (truth Q) ≤ T^2) :
    (∫ p, f p.1.1 * g p.1.1 ∂μ) - (∫ p, readout f p * readout g p ∂μ) ≤ T := by
  let a := readout f
  let b := forecast ν X U (J ∪ P) D ∅ f
  let z (p : Sample) := g p.1.1
  have hU := hl.mono (Finset.coe_subset.mpr (union_subset hj (hq.trans sdiff_subset)))
  have hV := hr.mono (Finset.coe_subset.mpr (union_subset hj hp))
  have ha : Bounded a := bounded _ _ _ _ _ hf hb
  have hB : Bounded b := bounded _ _ _ _ _ hf hb
  have hz : Bounded z := ⟨hg.comp measurable_fst.fst,1,fun _ => hg' _⟩
  have ho : On J D ∅ a := forecast_on ν X J hd (by simp) hf hU
  have hi : On (J ∪ P) D ∅ z := fun _ _ h _ _ => hr h
  have ht : (∫ p, z p ^ 2 ∂μ) ≤ 1 :=
    (le_abs_self _).trans (abs_mean μ fun p => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hg' _))
  have hs : (∫ p, (b p - a p) ^ 2 ∂μ) ≤ T^2 := (paid hν hj hp hq hd hf hb hl).trans he
  have hm := (integral_mul_sq_le μ (hB.sub ha) hz).trans
    (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) ht)
  have h₁ : (∫ p, f p.1.1 * g p.1.1 ∂μ) = ∫ p, b p * z p ∂μ := by
    have h := project (X := X) hν (union_subset hj hp) hd hf hU hb hz hi
    simpa only [z,b,mul_comm (g _)] using h
  have h₂ := project (X := X) hν hj hd hg hV hg' ha ho
  change _ - (∫ p, a p * readout g p ∂μ) ≤ T
  rw [h₁,← h₂]
  change (∫ p, b p * z p ∂μ) - (∫ p, a p * z p ∂μ) ≤ T
  rw [← integral_sub ((hB.mul hz).integrable μ) ((ha.mul hz).integrable μ)]
  simp_rw [← sub_mul]
  exact (le_abs_self _).trans ((sq_le_sq.mp (hm.trans hs)).trans_eq (abs_of_nonneg hT))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
