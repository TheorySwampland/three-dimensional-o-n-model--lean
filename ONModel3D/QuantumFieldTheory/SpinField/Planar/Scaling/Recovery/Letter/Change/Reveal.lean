module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Local.Law

/-! Comparing two letter experiments before and after revealing
the outer ring. Both comparisons are averaged over the same free box,
including the true spins on the revealed tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Posterior
open Gap.Report (Test)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Block (tile width center ball region)
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {S T : I × Fin 2 → Observable}

private theorem redraw (D : Finset Site) (hS : ∀ u, Measurable (S u))
    (hT : ∀ u, Measurable (T u)) {E : Type} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : E → ProbabilityMeasure Ω} (κ : Kernel E Ω) [IsMarkovKernel κ]
    (hκ : ∀ e, κ e = (P e).toMeasure) (h : κ ∘ₘ π = μ)
    {F : Observable} (hf : Test F 2)
    (hr : ∀ᵐ e ∂π, ∀ᵐ σ ∂(κ e), F σ = price D S T (P e)) :
    (∫ σ, likelihood S 0 σ * F σ ∂μ) ≤
      2 * ∫ σ, |likelihood S 0 σ - likelihood T 0 σ| ∂μ := by
  have hf' := ((weight_test hS).mul hf).integrable μ
  have hd : Integrable (fun σ => |likelihood S 0 σ - likelihood T 0 σ|) μ :=
    (((weight_test hS).integrable μ).sub ((weight_test hT).integrable μ)).abs
  rw [← h,Measure.comp_eq_comp_const_apply] at hf' hd ⊢
  rw [Kernel.integral_comp hf',Kernel.integral_comp hd,← integral_const_mul]
  refine integral_mono_ae hf'.integral_comp (hd.integral_comp.const_mul 2) ?_
  filter_upwards [hr] with e he
  change (∫ σ, likelihood S 0 σ * F σ ∂κ e) ≤
    2 * ∫ σ, |likelihood S 0 σ - likelihood T 0 σ| ∂κ e
  rw [integral_congr_ae (show (fun σ => likelihood S 0 σ * F σ) =ᵐ[κ e]
    fun σ => likelihood S 0 σ * price D S T (P e) from
      he.mono fun _ hσ => congrArg (_ * ·) hσ),integral_mul_const,hκ e]
  exact price_le _ _ hS hT

abbrev free (c : Site) (L : ℕ) (v : Site) := Block.law (center c L v) (5 * width L)

def before (c : Site) (L : ℕ) (v : Site) (J : Finset Site)
    (S T : I × Fin 2 → Observable) (σ : Ω) :=
  price (tile c L v) S T (Block.referencePrior c L v J σ)

def after (c : Site) (L : ℕ) (v : Site) (J : Finset Site)
    (S T : I × Fin 2 → Observable) (σ : Ω) :=
  price (tile c L v) S T (updateLaw betaChi (ball c L v 3 \ region c L J) σ)

variable (c : Site) (L : ℕ) (v : Site) (J : Finset Site)
    (hS : ∀ u, Measurable (S u)) (hT : ∀ u, Measurable (T u))

include hS hT

theorem before_test : Test (before c L v J S T) 2 :=
  price_test (tile c L v) hS hT (P := Block.referencePrior c L v J)
    ((Block.baseline c L v J).comap (read (region c L J))
      (continuous_read _).measurable) (fun _ => rfl)

theorem after_test : Test (after c L v J S T) 2 :=
  price_test (tile c L v) hS hT (P := updateLaw betaChi (ball c L v 3 \ region c L J))
    (specification 2 betaChi _) (fun _ => rfl)

local instance : Nonempty (SpinConfiguration 2) := ⟨exterior 0⟩

theorem before_le :
    (∫ σ, likelihood S 0 σ * before c L v J S T σ ∂(free c L v).toMeasure) ≤
      2 * ∫ σ, |likelihood S 0 σ - likelihood T 0 σ| ∂(free c L v).toMeasure := by
  let X := read (N := 2) (region c L J)
  let μ := (free c L v).toMeasure
  let K := Block.baseline c L v J
  have hx : Measurable X := (continuous_read _).measurable
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have he : K ∘ₘ μ.map X = μ :=
    (condDistrib_comp_map hx.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  refine redraw (tile c L v) hS hT (P := fun e => ⟨K e,inferInstance⟩)
    K (fun _ => rfl) he (before_test c L v J hS hT) ?_
  have ht : ∀ᵐ p ∂μ.map X ⊗ₘ K, X p.2 = p.1 := by
    have hj : μ.map X ⊗ₘ K = μ.map (fun σ => (X σ,id σ)) :=
      compProd_map_condDistrib hx.aemeasurable measurable_id.aemeasurable
    rw [hj]
    exact (ae_map_iff (hx.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hx.comp measurable_snd) measurable_fst)).mpr
        (.of_forall fun _ => rfl)
  filter_upwards [Measure.ae_ae_of_ae_compProd ht] with e he'
  filter_upwards [he'] with σ hσ
  change X σ = e at hσ
  subst e
  rfl

theorem after_le (hs : ∀ i, Block.Local L (S i)) (ht : ∀ i, Block.Local L (T i))
    (hj : J ∈ Block.pinsets v) :
    (∫ σ, likelihood S 0 σ * after c L v J S T σ ∂(free c L v).toMeasure) ≤
      2 * ∫ σ, |likelihood S 0 σ - likelihood T 0 σ| ∂(free c L v).toMeasure := by
  let D := ball c L v 3 \ region c L J
  refine redraw (tile c L v) hS hT (P := updateLaw betaChi D) (π := (free c L v).toMeasure)
    (specification 2 betaChi D) (fun _ => rfl) (Pulse.free_updates c L v J)
    (after_test c L v J hS hT) (.of_forall fun σ => ?_)
  have hh : ∀ᵐ τ ∂(updateLaw betaChi D σ).toMeasure,
      ∀ x ∈ region c L J ∪ Block.ring c L v, τ x = σ x := by
    rw [updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map]
    refine ae_all_iff.mpr fun x => ?_
    by_cases hx : x ∈ region c L J ∪ Block.ring c L v
    · have hd : x ∉ D := by
        intro h
        rcases Finset.mem_union.mp hx with hx|hx
        · exact (Finset.mem_sdiff.mp h).2 hx
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp h).1
      simp only [hx,forall_const]
      refine (ae_map_iff (continuous_fill D σ).measurable.aemeasurable
        (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)).mpr ?_
      exact .of_forall fun _ => by simp [fillRegion,hd]
    exact .of_forall fun _ h => (hx h).elim
  filter_upwards [hh] with τ h
  exact congrArg₂ tvDist (Block.pinned_depends (c := c) S hS 0 hs hj h)
    (Block.pinned_depends (c := c) T hT 0 ht hj h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change
end
