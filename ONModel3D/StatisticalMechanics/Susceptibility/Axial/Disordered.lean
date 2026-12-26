module

public import ONModel3D.StatisticalMechanics.Susceptibility.Axial.Transfer
public import ONModel3D.StatisticalMechanics.Susceptibility.Bulk.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Tail.Result

/-! Combine the field estimates in the zero-magnetization case of the axial product bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Axial

open Filter MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ}

theorem disordered (hN : 3 ≤ N.val) (hd : β ∈ divergenceSet N)
    (hz : spontaneousMagnetization N β = 0) (ha : Mass.Estimate N β) :
    ProductBound (isotropicState N β) := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let k : Fin N := ⟨2,by omega⟩
  have hij : i ≠ j := fun h => (by decide : 0 ≠ (1:ℕ)) (congrArg Fin.val h)
  have hik : i ≠ k := fun h => (by decide : 0 ≠ (2:ℕ)) (congrArg Fin.val h)
  have hjk : j ≠ k := fun h => (by decide : 1 ≠ (2:ℕ)) (congrArg Fin.val h)
  obtain ⟨B,hB,hg⟩ := Response.bound N β
  have hm := Bulk.moment hN hij hik hjk hd ha hB hg
  refine Annulus.bound hN hij hik hjk hd hz hm fun h5 => ?_
  let l : Fin N := ⟨3,by omega⟩
  have hx : Torus.Axes i j k l :=
    ⟨hij,hik,fun h => (by decide : 0 ≠ (3:ℕ)) (congrArg Fin.val h),
      hjk,fun h => (by decide : 1 ≠ (3:ℕ)) (congrArg Fin.val h),
      fun h => (by decide : 2 ≠ (3:ℕ)) (congrArg Fin.val h),h5⟩
  exact Tail.cubic hN hij hd.1 hm (Weak.of_average hx hd.1 hm ha hB hg)

theorem of_average (hN : 2 ≤ N.val) (hβ : 0 < β) (ha : Mass.Estimate N β)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hd : ¬ Summable (correlation ν)) :
    ProductBound ν := by
  have hx : β ∈ divergenceSet N := ⟨hβ,ν,ht,hg,hd⟩
  exact stationary hN hβ ht hg (of_disordered hN hx fun h3 hz => disordered h3 hx hz ha)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Axial
end
