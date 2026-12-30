module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cubic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Gibbs
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Tensor
import Mathlib.Tactic.Ring

/-! A rotation of the internal space acts on a reading through constant
coefficients on the outer colours. A cubic symmetry of the lattice moves
the outer points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position direction)
open Stress.Fixed
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {n : ℕ} {X : Ω → ℝ}

theorem integral_rotated (b : Length.Band) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    {f : Ω → ℝ} (hf : Continuous f) :
    (∫ σ, f (rotateConfig U σ) ∂(XY.freeState b).toMeasure) =
      ∫ σ, f σ ∂(XY.freeState b).toMeasure := by
  rw [← integral_map (rotateConfig U).measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ σ, f σ ∂(rotateLaw U (XY.freeState b)).toMeasure) = _
  rw [show rotateLaw U (XY.freeState b) = XY.freeState b from
    XY.freeState_isotropic (Length.in_band b.property).1.le U]

/-- The matrix element of the inverse rotation. -/
def coefficient (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (i j : Fin 2) : ℝ :=
  U.symm (EuclideanSpace.single j (1:ℝ)) i

theorem inverse_apply (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (v : SpinSpace 2) (i : Fin 2) :
    U.symm v i = ∑ j : Fin 2, coefficient U i j * v j := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1:ℝ) + v 1 • EuclideanSpace.single 1 (1:ℝ) := by
    ext k
    fin_cases k
    · change v 0 = v 0 * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 +
        v 1 * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0
      simp
    · change v 1 = v 0 * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 +
        v 1 * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1
      simp
  let T : SpinSpace 2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (U.symm.toContinuousLinearEquiv : SpinSpace 2 →L[ℝ] SpinSpace 2)
  have h := congrArg T hv
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  refine h.trans ?_
  rw [Fin.sum_univ_two,mul_comm (coefficient U i 0),mul_comm (coefficient U i 1)]
  rfl

theorem entry_rotate (b : Length.Band) (z : Spacing) (hX : Continuous X)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (l : Fin n → Fin 2) (w : Fin n → Site) :
    entry b z (fun σ => X (rotateConfig U σ)) l w =
      ∑ p : Fin n → Fin 2, (∏ k, coefficient U (l k) (p k)) * entry b z X p w := by
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f (XY.freeState b).toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  let g (σ : Ω) := X σ * ∏ k, U.symm (σ (w k)).val (l k)
  have hg (σ : Ω) : g σ = ∑ p : Fin n → Fin 2, (∏ k, coefficient U (l k) (p k)) *
      (X σ * ∏ k, (σ (w k)).val (p k)) := by
    unfold g
    simp only [inverse_apply]
    rw [Finset.prod_univ_sum,Finset.mul_sum,Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hgc : Continuous g := by
    rw [show g = _ from funext hg]
    exact continuous_finsetSum _ fun p _ => continuous_const.mul (hX.mul (word_continuous p w))
  have h := integral_rotated b U hgc
  have hgr (σ : Ω) : g (rotateConfig U σ) = X (rotateConfig U σ) * ∏ k, (σ (w k)).val (l k) := by
    refine congrArg (X (rotateConfig U σ) * ·) (Finset.prod_congr rfl fun k _ => ?_)
    exact congrArg (fun v : SpinSpace 2 => v (l k)) (U.symm_apply_apply (σ (w k)).val)
  simp only [hgr] at h
  unfold entry
  rw [h]
  simp only [hg]
  have hs := integral_finsetSum (μ := (XY.freeState b).toMeasure) Finset.univ
    (f := fun (p : Fin n → Fin 2) (σ : Ω) => (∏ k, coefficient U (l k) (p k)) *
      (X σ * ∏ k, (σ (w k)).val (p k)))
    fun p _ => hi (continuous_const.mul (hX.mul (word_continuous p w)))
  refine (congrArg (z.val^n * ·) hs).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul]
  ring

/-- The coefficients of the internal average, independent of the row. -/
def averageCoefficient (l p : Fin n → Fin 2) : ℝ :=
  ∫ g, ∏ k, coefficient (spinAction (N := 2) g) (l k) (p k) ∂(uniformGroup 2).toMeasure

private theorem coefficient_continuous (i j : Fin 2) :
    Continuous fun g : SpinGroup 2 => coefficient (spinAction g) i j := by
  have h (g : SpinGroup 2) (v : SpinSpace 2) : (spinAction g).symm v = g.val v := by
    apply (spinAction g).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (fun u : SpinGroup 2 => u.val v) (inv_mul_cancel g).symm
  have hc : Continuous fun g : SpinGroup 2 => g.val (EuclideanSpace.single j (1:ℝ)) :=
    continuous_subtypeVal.clm_apply continuous_const
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc).congr fun g => ?_
  exact congrArg (fun v : SpinSpace 2 => v i) (h g _).symm

theorem entry_internal (b : Length.Band) (z : Spacing) (hX : Continuous X)
    (l : Fin n → Fin 2) (w : Fin n → Site) : entry b z (internalAverage X) l w =
      ∑ p : Fin n → Fin 2, averageCoefficient l p * entry b z X p w := by
  have hc : Continuous fun x : SpinGroup 2 × Ω => X (rotateConfig (spinAction x.1) x.2) :=
    hX.comp (continuous_group_config 2)
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn (hX.continuousOn (s := Set.univ))
  have hav := (entry_average (uniformGroup 2) b z l w hc.measurable (A := A)
    (fun g => ((hX.comp (rotateConfig (spinAction g)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))) fun g => by
        refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const A)
          (.of_forall fun σ => hA _ (Set.mem_univ _))).trans ?_
        rw [integral_const,probReal_univ,one_smul]).2
  refine hav.trans ((integral_congr_ae (.of_forall fun g =>
    entry_rotate b z hX (spinAction g) l w)).trans ?_)
  rw [integral_finsetSum _ fun p _ => ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_mul_const]
    rfl
  · exact ((continuous_finsetProd _ fun k _ =>
      coefficient_continuous (l k) (p k)).integrable_of_hasCompactSupport
        (.of_compactSpace _)).mul_const _

/-- The action of a cubic symmetry on the points of space. -/
def turnPoint (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (y : Point 2) : Point 2 :=
  fun i => (direction (s i) : ℝ) * y (π i)

private theorem direction_abs (s : Bool) : |(direction s : ℝ)| = 1 := by
  cases s <;> simp [direction]

theorem turnPoint_norm (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (y : Point 2) :
    ‖turnPoint π s y‖ = ‖y‖ := by
  have h (i : Fin 3) : ‖turnPoint π s y i‖ = ‖y (π i)‖ := by
    rw [turnPoint,Real.norm_eq_abs,abs_mul,direction_abs,one_mul,Real.norm_eq_abs]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · rw [h]
    exact norm_le_pi_norm y _
  · have := norm_le_pi_norm (turnPoint π s y) (π.symm i)
    rwa [h,Equiv.apply_symm_apply] at this

theorem turnPoint_continuous (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Continuous (turnPoint π s) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply (π i))

theorem turnPoint_sub (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (x y : Point 2) :
    turnPoint π s x - turnPoint π s y = turnPoint π s (x - y) := by
  funext i
  simp only [turnPoint,Pi.sub_apply]
  ring

theorem position_turn (a : Spacing) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (x : Site) :
    position a (signedPermutation π (direction ∘ s) x) = turnPoint π s (position a x) := by
  funext i
  change a.val * ((direction (s i) * x (π i) : ℤ) : ℝ) = direction (s i) * (a.val * x (π i))
  push_cast
  ring

theorem Apart.turn {ρ : ℝ} {y : Config 2 n} (h : Apart ρ y) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) : Apart ρ (turnPoint π s ∘ y) :=
  ⟨fun i => (h.1 i).trans_eq (turnPoint_norm π s _).symm,fun i j hij => by
    rw [Function.comp_apply,Function.comp_apply,turnPoint_sub,turnPoint_norm]
    exact h.2 i j hij⟩

theorem entry_turn (b : Length.Band) (z : Spacing) (hX : Continuous X)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (l : Fin n → Fin 2) (w : Fin n → Site) :
    entry b z (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) l w =
      entry b z X l (signedPermutation π.symm (direction ∘ (s ∘ π.symm)) ∘ w) :=
  congrArg (z.val^n * ·) (integral_signedPermutation_mul
    (Length.input b).reflected.cubic
    (.of_continuous hX) (.of_continuous (word_continuous l w)) π s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
