module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Reported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Truncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exchange one letter of a word. The posterior changes by a ratio of
letter probabilities, and seen from the spins outside a large box this
ratio is almost constant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (region tile)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L m n N : ℕ} {ν : ProbabilityMeasure Ω} {P : Sensor A 0 L} {κ : ℝ}

/-- The ratio of the probabilities of two letters at one site. -/
@[expose] def swap (P : Sensor A 0 L) (i : Site) (a : A) (w : Site → A) (σ : Ω) : ℝ :=
  (P.read σ i).mass a / (P.read σ i).mass (w i)

theorem swap_mul (P : Sensor A 0 L) (w : Site → A) {i : Site} (a : A) {V : Finset Site} (hi : i ∈ V)
    (σ : Ω) : swap P i a w σ * chance P w V σ = chance P (update w i a) V σ := by
  have hp := (P.read σ i).positive (w i)
  rw [chance,chance,← Finset.mul_prod_erase V _ hi,← Finset.mul_prod_erase V (fun j =>
    (P.read σ j).mass (update w i a j)) hi,update_self,swap,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem weight_chance (P : Sensor A 0 L) (w : Site → A) (N : ℕ) :
    P.weight ((box N).restrict w) = chance P w (box N) := by
  funext σ
  change (∏ i : ↥(box N), (P.read σ i.val).mass (w i.val)) = _
  exact Finset.prod_coe_sort (box N) fun i => (P.read σ i).mass (w i)

theorem swap_bounds (hκ : 0 < κ) (hP : Floor P κ) (i : Site) (a : A) (w : Site → A) (σ : Ω) :
    κ ≤ swap P i a w σ ∧ swap P i a w σ ≤ κ⁻¹ := by
  have hp := (P.read σ i).positive (w i)
  have h₁ := (P.read σ i).le_one (w i)
  have h₂ := (P.read σ i).le_one a
  constructor
  · rw [swap,le_div_iff₀ hp]
    exact (mul_le_of_le_one_right hκ.le h₁).trans (hP σ i a)
  · rw [swap,div_le_iff₀ hp,inv_mul_eq_div,le_div_iff₀ hκ]
    exact (mul_le_of_le_one_left hκ.le h₂).trans (hP σ i (w i))

theorem swap_test (hκ : 0 < κ) (hP : Floor P κ) (i : Site) (a : A) (w : Site → A) :
    Test (swap P i a w) κ⁻¹ :=
  ⟨(P.measurable i a).div (P.measurable i (w i)),fun σ => by
    have h := swap_bounds hκ hP i a w σ
    rw [abs_of_pos (hκ.trans_le h.1)]
    exact h.2⟩

theorem swap_depends (P : Sensor A 0 L) {i : Site} {m : ℕ} (hi : i ∈ box m) (a : A) (w : Site → A) :
    DependsOn (swap P i a w) (region 0 L (box m) : Set Site) := by
  intro σ τ h
  have hs (b : A) : (P.read σ i).mass b = (P.read τ i).mass b :=
    P.support i b fun x hx => h x (Block.tile_subset hi hx)
  rw [swap,swap,hs,hs]

/-- The same ratio after the spins inside V are integrated. -/
@[expose] def seen (P : Sensor A 0 L) (V : Finset Site) (i : Site) (a : A) (w : Site → A) (σ : Ω) : ℝ :=
  Real.exp (load P (update w i a) V σ - load P w V σ)

theorem seen_resample (P : Sensor A 0 L) (w : Site → A) {i : Site} (a : A) {V : Finset Site}
    (hi : i ∈ V) (hV : V ⊆ box N) (σ : Ω) :
    (∫ τ, swap P i a w τ ∂(resample P ((box N).restrict w) V σ).toMeasure) = seen P V i a w σ := by
  have hp (x : Site → A) : 0 < total (region 0 L V) (chance P x V) σ :=
    total_pos (chance_bounded ..) (chance_pos P x V) _ _
  have hm : Measurable (swap P i a w) := (P.measurable i a).div (P.measurable i (w i))
  rw [resample_chance P w hV hm]
  simp only [swap_mul P w a hi]
  rw [seen,load,load,Real.exp_sub,Real.exp_log (hp _),Real.exp_log (hp _)]

theorem seen_away (P : Sensor A 0 L) (V : Finset Site) (i : Site) (a : A) (w : Site → A) {σ τ : Ω}
    (h : ∀ x ∉ region 0 L V, σ x = τ x) : seen P V i a w σ = seen P V i a w τ := by
  have hh (x : Site → A) : load P x V σ = load P x V τ :=
    load_congr P x V fun z hz => h z (mt Block.mem_region.mp hz)
  rw [seen,seen,hh,hh]

theorem measurable_seen (P : Sensor A 0 L) (V : Finset Site) (i : Site) (a : A) (w : Site → A) :
    Measurable (seen P V i a w) :=
  ((measurable_load P _ V).sub (measurable_load P _ V)).exp

theorem seen_bounds (hκ : 0 < κ) (hP : Floor P κ) (w : Site → A) {i : Site} (a : A) {V : Finset Site}
    (hi : i ∈ V) (σ : Ω) : κ ≤ seen P V i a w σ ∧ seen P V i a w σ ≤ κ⁻¹ := by
  obtain ⟨N,hN⟩ := (eventually_subset_box V).exists
  have h := swap_test hκ hP i a w
  have h₁ := h.integrable (resample P ((box N).restrict w) V σ).toMeasure
  rw [← seen_resample P w a hi hN σ]
  have hb := swap_bounds hκ hP i a w
  constructor
  · refine le_trans (by rw [integral_const,probReal_univ,one_smul]) (integral_mono
      (integrable_const κ) h₁ fun τ => (hb τ).1)
  · refine (integral_mono h₁ (integrable_const κ⁻¹) fun τ => (hb τ).2).trans
      (by rw [integral_const,probReal_univ,one_smul])

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The posterior of the changed word. -/
theorem posterior_swap (P : Sensor A 0 L) (ν : ProbabilityMeasure Ω) (w : Site → A) {i : Site} (a : A)
    (hi : i ∈ box N) (F : Ω → ℝ) :
    P.mass ν ((box N).restrict (update w i a)) *
        (∫ σ, F σ ∂P.posterior ν N ((box N).restrict (update w i a))) =
      P.mass ν ((box N).restrict w) *
        ∫ σ, swap P i a w σ * F σ ∂P.posterior ν N ((box N).restrict w) := by
  rw [P.posterior_mean,P.posterior_mean]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [weight_chance,weight_chance,← swap_mul P w a hi]
  ring

/-- A function of the outer spins sees only the integrated ratio. -/
theorem posterior_seen (hν : IsFreeBoundaryState betaChi ν) (hκ : 0 < κ) (hP : Floor P κ)
    (w : Site → A) {i : Site} (a : A) {V : Finset Site} (hi : i ∈ V) (hV : V ⊆ box N) {F : Ω → ℝ}
    {B : ℝ} (hF : Test F B) (hF' : ∀ σ τ : Ω, (∀ x ∉ region 0 L V, σ x = τ x) → F σ = F τ) :
    (∫ σ, swap P i a w σ * F σ ∂P.posterior ν N ((box N).restrict w)) =
      ∫ σ, seen P V i a w σ * F σ ∂P.posterior ν N ((box N).restrict w) := by
  have h := Stress.Fixed.Construction.Posterior.conditioned.gibbs (ν := ν) _
    (P.measurable_code ((box N).restrict w)) 0 (free_isGibbs hν) (region 0 L V)
      ((swap_test hκ hP i a w).mul hF)
  refine h.symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  change (∫ τ, swap P i a w τ * F τ ∂(resample P ((box N).restrict w) V σ).toMeasure) = _
  have hf : (∫ τ, swap P i a w τ * F τ ∂(resample P ((box N).restrict w) V σ).toMeasure) =
      ∫ τ, swap P i a w τ * F σ ∂(resample P ((box N).restrict w) V σ).toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [resample_fixed (P := P) (y := (box N).restrict w) (V := V) (σ := σ)] with τ ht
    rw [hF' τ σ fun x hx => ht x (mt Block.mem_region.mpr hx)]
  rw [hf,integral_mul_const,seen_resample P w a hi hV]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
