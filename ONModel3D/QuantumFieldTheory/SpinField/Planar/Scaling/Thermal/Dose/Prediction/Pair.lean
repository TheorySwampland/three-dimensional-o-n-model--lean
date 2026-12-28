module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Leg

/-! The residual projection is a sum of at most two true products
over nonempty groups. Each thermal correction stays with its own
remaining group when a magnetic pair is split. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Finset Forest Cumulant MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {R n : ℕ} {s : Finset (Label n)}

theorem over_groups {I L : Type} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    (g : I → L) (s : Finset I) (F : Finset I → ℝ) (hF : F ∅ = 1) :
    ∏ A ∈ leftover g s, F A = ∏ l, F (residual g s l) := by
  let D := univ.filter fun l => residual g s l ≠ ∅
  have he : leftover g s = D.image (residual g s) := by
    ext A
    rw [mem_leftover,mem_image]
    constructor
    · rintro ⟨ha,l,rfl⟩
      exact ⟨l,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨(mem_filter.mp hl).2,l,rfl⟩
  have hi : Set.InjOn (residual g s) (D : Set L) := by
    intro l hl m _ he
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp (mem_filter.mp hl).2
    have hm : i ∈ residual g s m := he ▸ hi
    exact (mem_residual.mp hi).2.symm.trans (mem_residual.mp hm).2
  rw [he,prod_image hi]
  exact prod_subset (subset_univ _) fun l hl h => by
    have h₀ : residual g s l = ∅ := Classical.byContradiction fun hn => h (mem_filter.mpr ⟨hl,hn⟩)
    rw [h₀,hF]

theorem pair_product (hs : ∀ i ∈ s, heat i)
    (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2) (σ : SpinConfiguration 2) :
    (∏ i ∈ sᶜ, if heat i then 1 else leg ν R flag j (x i) σ) =
      leg ν R flag j (x (.inr 0)) σ * leg ν R flag j (x (.inr 1)) σ := by
  rw [prod_subset (subset_univ _) (fun i _ hi => ite_eq_left (hs i (notMem_compl.mp hi))),
    Fintype.prod_sum_type]
  simp [heat,Fin.prod_univ_two]

theorem grouped (hs : ∀ i ∈ s, heat i) (M R K : ℕ)
    (x : Label n → LatticeBond) (g : Label n → Label n)
    (flag : Bool) (j : Fin 2) (σ : SpinConfiguration 2) :
    ∏ A ∈ leftover g s, group ν T M R K x flag j A σ =
      remainder ν T M R K x g s σ *
        (leg ν R flag j (x (.inr 0)) σ * leg ν R flag j (x (.inr 1)) σ) := by
  rw [over_groups g s (fun A => group ν T M R K x flag j A σ) (group_empty ..)]
  simp only [group,prod_mul_distrib,Cumulant.residual,prod_fiberwise,pair_product hs]
  rfl

theorem projection_group (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hs : ∀ i ∈ s, heat i) (T : ℕ → ℝ) (M K : ℕ) (x : Label n → LatticeBond)
    (g : Label n → Label n) (flag : Bool) :
    projection ν T M R K x g s flag =
      ∑ j ∈ colors flag,
        ∫ σ, ∏ A ∈ leftover g s, group ν T M R K x flag j A σ ∂ν.toMeasure := by
  have hi (j : Fin 2) : Integrable
      (fun σ => ∏ A ∈ leftover g s, group ν T M R K x flag j A σ) ν.toMeasure :=
    (continuous_finsetProd _ fun _ _ => continuous_group _ _ _ _ _ _ _ _ _).integrable_of_hasCompactSupport
       (.of_compactSpace _)
  rw [← integral_finsetSum _ fun j _ => hi j,projection]
  simp_rw [magnetic_leg hν hR, mul_sum, grouped hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
