module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Replace
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Integrate

/-! One exchange step in the joint exponential test and iteration over
all retained panels, os/vector/surface.md, lines 54–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {p : Side → Panel} {s : Finset Side} {i : Side}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {F : SpinConfiguration N → ℝ}

private theorem update_eq {D : Finset Site} (β : ℝ) (σ : SpinConfiguration N)
    {u v : SpinConfiguration N → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ η, u (fillRegion D σ η) = v (fillRegion D σ η)) :
    (∫ ξ, u ξ ∂(updateLaw β D σ).toMeasure) = ∫ ξ, v ξ ∂(updateLaw β D σ).toMeasure := by
  let f : C(SpinConfiguration N,ℝ) := ⟨u,hu⟩
  let g : C(SpinConfiguration N,ℝ) := ⟨v,hv⟩
  change (∫ ξ, f ξ ∂(updateLaw β D σ).toMeasure) = ∫ ξ, g ξ ∂(updateLaw β D σ).toMeasure
  rw [integral_updateLaw,integral_updateLaw]
  simp only [resample,finiteExpectation,f,g,ContinuousMap.coe_mk,h]

private theorem leftContinuous {f : SpinConfiguration N → SpinConfiguration N → ℝ}
    (hc : Continuous (Function.uncurry f)) (τ : SpinConfiguration N) :
    Continuous (fun ξ => f ξ τ) :=
  hc.comp (continuous_id'.prodMk (continuous_const (y := τ)))

private theorem transfer_update (P : Panel) (hβ : 0 ≤ β) (σ τ : SpinConfiguration N)
    {u v : SpinConfiguration N → ℝ} (hu : Continuous u) (hv : Continuous v)
    {H : Pattern N P.base → ℝ} (hH : Continuous H) (hn : ∀ x, 0 ≤ H x)
    (ha : ∀ η, u (fillRegion P.interior σ η) = H (P.row (fillRegion P.interior σ η)) *
      Real.exp (-P.loss hβ (fillRegion P.interior σ η) τ))
    (hb : ∀ η, v (fillRegion P.interior τ η) = H (P.row (fillRegion P.interior τ η))) :
    (∫ ξ, u ξ ∂(updateLaw β P.interior σ).toMeasure) ≤
      Real.exp (2 * P.expense β) * ∫ ξ, v ξ ∂(updateLaw β P.interior τ).toMeasure := by
  have hg : Continuous (fun ξ => H (P.row ξ)) := hH.comp P.continuous_row
  have hl : Continuous (fun ξ => P.loss hβ ξ τ) :=
    leftContinuous (P.continuous_loss hβ) τ
  have h₁ := update_eq (D := P.interior) β σ hu (hg.mul hl.neg.rexp) ha
  have h₂ := update_eq (D := P.interior) β τ hv hg hb
  exact h₁.trans_le ((P.transfer hβ σ τ ⟨H,hH⟩ hn).trans_eq
    (congrArg (Real.exp (2 * P.expense β) * ·) h₂.symm))

theorem exchange_step (hd : Pairwise (fun i j => Disjoint (p i).slab (p j).slab))
    (hi : i ∉ s) (hF : Continuous F) (hf : DependsOn F (centersOf p Finset.univ : Set Site))
    (hβ : 0 ≤ β) (hμ : ∀ i, Updates β (p i).interior μ)
    (hν : ∀ i, Updates β (p i).interior ν) :
    (∫ σ, ∫ τ, stage p F hβ (insert i s) σ τ ∂ν.toMeasure ∂μ.toMeasure) ≤
      Real.exp (2 * (p i).expense β) * ∫ σ, ∫ τ, stage p F hβ s σ τ ∂ν.toMeasure ∂μ.toMeasure := by
  refine integrate_transfer (D := (p i).interior) (C := Real.exp (2 * (p i).expense β))
    (F := stage p F hβ (insert i s)) (G := stage p F hβ s) (continuous_stage p hF hβ (insert i s))
    (continuous_stage p hF hβ s) (hμ i) (hν i) fun σ τ => ?_
  let H := fun x => Real.exp
    (F (insertRow (p i) (patch (centersOf p s) σ τ) x) - losses p hβ s σ τ)
  have hh : Continuous H :=
    ((hF.comp (continuous_insertRow (p i) (patch (centersOf p s) σ τ))).sub continuous_const).rexp
  exact transfer_update (p i) hβ σ τ
    (u := fun ξ => stage p F hβ (insert i s) ξ τ) (v := stage p F hβ s σ)
    (leftContinuous (continuous_stage p hF hβ (insert i s)) τ)
    (continuous_curry σ (continuous_stage p hF hβ s))
    hh (fun _ => (Real.exp_pos _).le)
    (stage_insert hd hi F hβ σ τ) (stage_keep hd hi F hf hβ σ τ)

theorem exchange_bound (hd : Pairwise (fun i j => Disjoint (p i).slab (p j).slab))
    (hF : Continuous F) (hf : DependsOn F (centersOf p Finset.univ : Set Site))
    (hβ : 0 ≤ β) (hμ : ∀ i, Updates β (p i).interior μ)
    (hν : ∀ i, Updates β (p i).interior ν) (s : Finset Side) :
    (∫ σ, ∫ τ, stage p F hβ s σ τ ∂ν.toMeasure ∂μ.toMeasure) ≤
      Real.exp (∑ i ∈ s, 2 * (p i).expense β) * ∫ τ, Real.exp (F τ) ∂ν.toMeasure := by
  induction s using Finset.induction_on with
  | empty =>
    have h (σ τ : SpinConfiguration N) : patch ∅ σ τ = τ := by
      funext x
      simp [patch]
    simp [stage,centersOf,h,losses]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Real.exp_add,mul_assoc]
    exact (exchange_step hd hi hF hf hβ hμ hν).trans
      (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
