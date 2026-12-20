module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dissemination

/-! Shift the Dirichlet energy in all spin components, retaining the exact
single-spin constraint and the product of normalized surface measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

abbrev Config (N : ℕ+) (k : ℕ) := PeriodicConfig N (DyadicTorus k)
abbrev Fields (N : ℕ+) (k : ℕ) := Dissemination.Fields (Fin N) k

def component (η : Config N k) (j : Fin N) (x : DyadicTorus k) : ℝ := (η x).val j

def shiftedWeight (β : ℝ) (h : Fields N k) (η : Config N k) : ℝ :=
  ∏ j : Fin N, Real.exp (-(β/2) * isingTorusDirichlet (component η j + h j))

def shiftedPartition (β : ℝ) (h : Fields N k) : ℝ :=
  ∫ η, shiftedWeight β h η ∂spinProduct N (DyadicTorus k)

theorem continuous_component (j : Fin N) (x : DyadicTorus k) :
    Continuous fun η : Config N k => component η j x :=
  (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) j).comp
    (continuous_subtypeVal.comp (continuous_apply x))

theorem continuous_dirichlet {X : Type*} [TopologicalSpace X] {u : X → DyadicTorus k → ℝ}
    (h : ∀ x, Continuous fun z => u z x) : Continuous fun z => isingTorusDirichlet (u z) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
    ((h x).sub (h (x + isingTorusStep i))).mul ((h x).sub (h (x + isingTorusStep i)))

theorem continuous_shiftedWeight (β : ℝ) (h : Fields N k) :
    Continuous (shiftedWeight β h) := by
  unfold shiftedWeight
  refine continuous_finsetProd _ fun j _ => (continuous_const.mul ?_).rexp
  exact continuous_dirichlet (u := fun η => component η j + h j)
    fun x => (continuous_component j x).add continuous_const

theorem shiftedWeight_translate (β : ℝ) (h : Fields N k) (t : DyadicTorus k) (η : Config N k) :
    shiftedWeight β (fun j => isingTorusTranslateField t (h j)) (torusShift t η) =
      shiftedWeight β h η := by
  have he (j) : component (torusShift t η) j + isingTorusTranslateField t (h j) =
      isingTorusTranslateField t (component η j + h j) := by
    funext x
    simp [component,torusShift,isingTorusTranslateField,add_comm t]
  simp only [shiftedWeight,he,isingTorusDirichlet_translateField]

theorem shiftedPartition_translate (β : ℝ) (h : Fields N k) (t : DyadicTorus k) :
    shiftedPartition β (fun j => isingTorusTranslateField t (h j)) = shiftedPartition β h := by
  unfold shiftedPartition
  rw [← integral_spinProduct_reindex (Equiv.addLeft t)
    (shiftedWeight β (fun j => isingTorusTranslateField t (h j)))]
  exact integral_congr_ae (Eventually.of_forall fun η => shiftedWeight_translate β h t η)

theorem shiftedPartition_const (N : ℕ+) (k : ℕ) (β : ℝ) (c : Fin N → ℝ) :
    shiftedPartition β (fun j _ => c j : Fields N k) = shiftedPartition β (0 : Fields N k) := by
  apply integral_congr_ae
  filter_upwards with η
  simp only [shiftedWeight,isingTorusDirichlet,isingTorusDirichletBilinear,
    Pi.add_apply,Pi.zero_apply,add_sub_add_right_eq_sub,add_zero]

theorem polarizes_of_unshifted {J : Fields N k → ℝ}
    (ht : ∀ (h : Fields N k) (t : DyadicTorus k),
      J (fun a => isingTorusTranslateField t (h a)) = J h)
    (hp : ∀ (i : Fin 3) (h : Fields N k), 2 * J h ≤
      J (fun a => isingTorusPolarizeLower i (h a)) +
      J (fun a => isingTorusPolarizeUpper i (h a))) :
    Dissemination.Polarizes J := by
  intro i t h
  let u : Fields N k := fun a => isingTorusTranslateField t (h a)
  have he := hp i u
  rw [show J u = J h from ht h t] at he
  rw [← ht (fun a => isingTorusPolarizeLower i (u a)) (-t),
    ← ht (fun a => isingTorusPolarizeUpper i (u a)) (-t)] at he
  exact he

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
