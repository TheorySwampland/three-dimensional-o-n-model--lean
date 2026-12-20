module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergyBasic
public import MaximalCorrelation.Definition
public import NonzeroQFT.HankelMirrorVolume

/-! The spatial coordinate mirror on scalar and vector tests. Each second
coordinate derivative commutes with reflection. Vanishing on a closed
half-space passes to the negative Laplacian by continuity at the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror reflectSite)
open scoped LineDeriv

variable {N : ℕ+}

def planeFlip (i : Fin 3) : Point 2 ≃L[ℝ] Point 2 := (coordinateFieldMirror i).reflect

theorem planeFlip_apply (i : Fin 3) (x : Point 2) (j : Fin 3) :
    planeFlip i x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [planeFlip, coordinateFieldMirror, h]

theorem planeFlip_involutive (i : Fin 3) : Function.Involutive (planeFlip i) :=
  (coordinateFieldMirror i).reflect_involutive

theorem measurePreserving_planeFlip (i : Fin 3) : MeasurePreserving (planeFlip i) :=
  (coordinateFieldMirror i).measurePreserving_reflect

theorem samplePoint_axisReflection (r : Scale) (i : Fin 3) (x : Site) :
    samplePoint r (axisReflection i 0 x) = planeFlip i (samplePoint r x) := by
  rw [samplePoint_eq_latticePoint, samplePoint_eq_latticePoint, planeFlip,
    (coordinateFieldMirror i).reflect_grid]
  congr 1
  change axisReflection i 0 x = reflectSite i x
  simp [axisReflection, reflectSite]

def vectorFlip (i : Fin 3) : SpinTest N →L[ℝ] SpinTest N :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (planeFlip i)

def scalarFlip (i : Fin 3) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (planeFlip i)

theorem vectorFlip_apply (i : Fin 3) (f : SpinTest N) (x : Point 2) :
    vectorFlip i f x = f (planeFlip i x) := rfl

theorem scalarFlip_apply (i : Fin 3) (g : RealTest) (x : Point 2) :
    scalarFlip i g x = g (planeFlip i x) := rfl

theorem vectorFlip_directionTest (i : Fin 3) (b : SpinSpace N) (g : RealTest) :
    vectorFlip i (directionTest b g) = directionTest b (scalarFlip i g) := by
  ext x : 1
  rfl

theorem hasCompactSupport_vectorFlip (i : Fin 3) {f : SpinTest N}
    (hf : HasCompactSupport (⇑f)) : HasCompactSupport (⇑(vectorFlip i f)) :=
  hf.comp_homeomorph (planeFlip i).toHomeomorph

theorem hasCompactSupport_scalarFlip (i : Fin 3) {g : RealTest}
    (hg : HasCompactSupport (⇑g)) : HasCompactSupport (⇑(scalarFlip i g)) :=
  hg.comp_homeomorph (planeFlip i).toHomeomorph

theorem planeFlip_single (i j : Fin 3) :
    planeFlip i (Pi.single j 1) =
      if j = i then -(Pi.single j 1 : Point 2) else Pi.single j 1 := by
  funext k
  by_cases h : j = i
  · subst j
    by_cases hk : k = i <;> simp [planeFlip_apply, hk]
  · by_cases hk : k = i
    · subst k
      simp [planeFlip_apply, h, Ne.symm h]
    · simp [planeFlip_apply, h, hk]

theorem scalarFlip_negativeLaplace (i : Fin 3) (g : RealTest) :
    scalarFlip i (negativeLaplace g) = negativeLaplace (scalarFlip i g) := by
  rw [negativeLaplace, negativeLaplace, map_neg, map_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro j _
  unfold scalarFlip
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, planeFlip_single]
  by_cases h : j = i <;> simp [h]

theorem tsupport_negativeLaplace_subset (g : RealTest) :
    tsupport (⇑(negativeLaplace g)) ⊆ tsupport (⇑g) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  rw [negativeLaplace_apply, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  have h' : x ∉ tsupport (fun y => fderiv ℝ g y (Pi.single i 1)) :=
    fun hx' => h (tsupport_fderiv_apply_subset ℝ (Pi.single i 1) hx')
  rw [fderiv_of_notMem_tsupport ℝ h']
  rfl

theorem negativeLaplace_zero_of_nonpos (i : Fin 3) (g : RealTest)
    (hg : ∀ x : Point 2, x i ≤ 0 → g x = 0) :
    ∀ x : Point 2, x i ≤ 0 → negativeLaplace g x = 0 := by
  let ev : Point 2 → ℝ := fun x => x i
  have hs : tsupport (⇑g) ⊆ {x : Point 2 | 0 ≤ x i} :=
    closure_minimal (fun x hx => le_of_not_gt fun h => hx (hg x h.le))
      (isClosed_le continuous_const (continuous_apply i))
  have hz : Set.EqOn (⇑(negativeLaplace g)) (fun _ => 0) (ev ⁻¹' Set.Iio 0) := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => not_le.mpr hx (hs (tsupport_negativeLaplace_subset g h))
  intro x hx
  apply hz.closure (negativeLaplace g).continuous continuous_const
  have ho : IsOpenMap ev := isOpenMap_eval i
  rw [← ho.preimage_closure_eq_closure_preimage (continuous_apply i), closure_Iio]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
