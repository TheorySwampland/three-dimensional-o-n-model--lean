module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite energy bounds the density of some spins given a finite set of
other spins, and with it their information about a third set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.Layer
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open LayerBridge.Exterior (read continuous_read)
open LayerBridge.Surface (inRegion_of_gibbs)
open Scaling.Equator.Window.Ramp.Budget (actual positive)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {J A C : Finset Site} {z : Site}

private theorem density_energy (A : Finset Site) (σ : Ω) :
    Real.exp (-(2 * (betaChi * (incidentBonds A).card))) ≤ density A σ ∧
      density A σ ≤ Real.exp (2 * (betaChi * (incidentBonds A).card)) := by
  have h₀ : density (∅ : Finset Site) σ = 1 := by
    have hw : ∀ η : Pattern 2 ∅, weight betaChi ∅ (fun x => (σ x).val) η = 1 := fun η => by
      simp [weight,incidentBonds]
    simp [density,conditionalDensity,hw]
  have h := abs_le.mp (log_cond_le (Subset.refl A) σ)
  rw [cond,show A \ A = ∅ from Finset.sdiff_self A,h₀,div_one] at h
  exact ⟨(Real.le_log_iff_exp_le (density_pos _ _)).mp h.1,(Real.log_le_iff_le_exp (density_pos _ _)).mp h.2⟩

/-- Finite energy of a density given a finite set of spins. -/
theorem log_known_le (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint J A) (σ : Ω) :
    |Real.log (known ν J A σ)| ≤ 2 * (betaChi * (incidentBonds A).card) := by
  let m := 2 * (betaChi * (incidentBonds A).card)
  let V := J ∪ A
  let p (τ : Ω) := windowDensity 2 J (betaChi,updateLaw betaChi V τ) (read J σ)
  have hV : V \ J = A := by
    rw [union_sdiff_left]
    exact sdiff_eq_self_of_disjoint hd.symm
  have hf (τ : Ω) : conditionalDensity betaChi V τ (read V σ) =
      p τ * density A (fillRegion V τ (read V σ)) := by
    have h := density_ratio (show J ⊆ V from subset_union_left) (fillRegion V τ (read V σ))
    have hr : read J (fillRegion V τ (read V σ)) = read J σ := funext fun x =>
      dite_eq_left (show x.val ∈ V from mem_union_left A x.property)
    rw [density_fill,hV,update_fill (Subset.refl V),hr] at h
    exact (div_eq_iff (density_pos _ _).ne').mp h
  have hp (τ : Ω) : 0 < p τ := windowDensity_pos _ _ _
  have hpc : Continuous p := ((windowDensity 2 J).continuous.comp
    (continuous_const.prodMk (continuous_updateLaw 2 betaChi V))).eval continuous_const
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcd (S : Finset Site) : Continuous fun τ : Ω => conditionalDensity betaChi S τ (read S σ) :=
    (continuous_conditionalDensity 2 S).comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hm : (∫ τ, p τ ∂ν.toMeasure) = actual ν J σ :=
    ((inRegion_of_gibbs (free_isGibbs hν) V V (Subset.refl V)).integral (hi (hcd J))).symm
  have ha : actual ν V σ = ∫ τ, conditionalDensity betaChi V τ (read V σ) ∂ν.toMeasure := rfl
  have hl : actual ν J σ * Real.exp (-m) ≤ actual ν V σ := by
    rw [ha,← hm,← integral_mul_const]
    refine integral_mono (hi (hpc.mul continuous_const)) (hi (hcd V)) fun τ => ?_
    change p τ * _ ≤ conditionalDensity betaChi V τ (read V σ)
    rw [hf]
    exact mul_le_mul_of_nonneg_left (density_energy A _).1 (hp τ).le
  have hu : actual ν V σ ≤ actual ν J σ * Real.exp m := by
    rw [ha,← hm,← integral_mul_const]
    refine integral_mono (hi (hcd V)) (hi (hpc.mul continuous_const)) fun τ => ?_
    change conditionalDensity betaChi V τ (read V σ) ≤ p τ * _
    rw [hf]
    exact mul_le_mul_of_nonneg_left (density_energy A _).2 (hp τ).le
  have h₀ := positive ν J σ
  refine abs_le.mpr ⟨(Real.le_log_iff_exp_le (known_pos ..)).mpr ?_,(Real.log_le_iff_le_exp (known_pos ..)).mpr ?_⟩
  · exact (le_div_iff₀ h₀).mpr (by rw [mul_comm]; exact hl)
  · exact (div_le_iff₀ h₀).mpr (by rw [mul_comm]; exact hu)

theorem info_small {N : ℕ} (k : ℕ) (hν : IsFreeBoundaryState betaChi ν) (hA : A ⊆ move z (box N))
    (hd : Disjoint (J ∪ C) A) :
    (∫ σ, |info ν J C A σ|^k ∂ν.toMeasure) ≤ (4 * (betaChi * (6 * (2*N+1)^3)))^k := by
  have hβ := Threshold.betaChi_pos.le
  have hc : ((incidentBonds A).card:ℝ) ≤ 6 * (2*N+1)^3 := by
    have h₁ : (incidentBonds A).card ≤ A.card*3 + A.card*3 := by
      refine (card_union_le _ _).trans (add_le_add ?_ (card_image_le.trans ?_)) <;>
        rw [card_product,card_univ,Fintype.card_fin]
    have h₂ : A.card ≤ (2*N+1)^3 := (card_le_card hA).trans_eq ((card_map _).trans (box_card N))
    have h₃ : (incidentBonds A).card ≤ 6 * (2*N+1)^3 := by omega
    exact_mod_cast h₃
  have hb (σ : Ω) : |info ν J C A σ| ≤ 4 * (betaChi * (6 * (2*N+1)^3)) := by
    rw [info,Real.log_div (known_pos ..).ne' (known_pos ..).ne']
    have h₁ := log_known_le hν hd σ
    have h₂ := log_known_le hν (hd.mono_left subset_union_left) σ
    have h₃ := mul_le_mul_of_nonneg_left hc hβ
    refine (abs_sub _ _).trans ?_
    linarith only [h₁,h₂,h₃]
  refine (integral_mono_of_nonneg (.of_forall fun σ => pow_nonneg (abs_nonneg _) k) (integrable_const _)
    (.of_forall fun σ => pow_le_pow_left₀ (abs_nonneg _) (hb σ) k)).trans_eq (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
