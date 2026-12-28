module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Recursion
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Inversion of a moving matrix with a uniformly nondegenerate constant
coefficient. The two inverse recursions do not require that any moving
series have a positive radius of convergence. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {A : Family ι E (F →L[ℝ] G)}

def Nondegenerate (l : Filter ι) (A : Family ι E (F →L[ℝ] G)) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ t in l, ∀ x : F, ‖x‖ ≤ C * ‖origin (A t) x‖

theorem nondegenerate_of_column {φ : Family ι F G} (hp : LowerBound l φ)
    (he : ∀ᶠ t in l, ∀ x, origin (A t) x = φ t 1 (fun _ => x)) :
    Nondegenerate l A := by
  obtain ⟨C, hC, hc⟩ := hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, hc] with t ht ht' x
  rw [ht]
  exact ht' x

private theorem mapped {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (K : X →L[ℝ] Y)
    {B : ι → X} (hB : B =O[l] fun _ => (1 : ℝ)) :
    (fun t => K (B t)) =O[l] fun _ => (1 : ℝ) := (K.isBigO_comp B l).trans hB

namespace Nondegenerate

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem constant (h : Nondegenerate l A) (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    ∃ B : ι → G →L[ℝ] F, (B =O[l] fun _ => (1 : ℝ)) ∧
      ∀ᶠ t in l, (origin (A t)).comp (B t) = ContinuousLinearMap.id ℝ G ∧
        (B t).comp (origin (A t)) = ContinuousLinearMap.id ℝ F := by
  obtain ⟨C, hC, hc⟩ := h
  have he (t : ι) (ht : ∀ x, ‖x‖ ≤ C * ‖origin (A t) x‖) :
      ∃ B : G →L[ℝ] F, ‖B‖ ≤ C ∧ (origin (A t)).comp B = ContinuousLinearMap.id ℝ G ∧
        B.comp (origin (A t)) = ContinuousLinearMap.id ℝ F := by
    let L := origin (A t)
    have hinj : Function.Injective L.toLinearMap := by
      intro x y hxy
      change L x = L y at hxy
      have hm : ‖x-y‖ ≤ C * ‖L (x-y)‖ := ht _
      rwa [map_sub, hxy, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hm
    let J := (L.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
    refine ⟨J.symm.toContinuousLinearMap, J.symm.toContinuousLinearMap.opNorm_le_bound hC.le ?_,
      ?_, ?_⟩
    · intro y
      have hu : ‖J.symm y‖ ≤ C * ‖J (J.symm y)‖ := ht (J.symm y)
      rwa [J.apply_symm_apply] at hu
    · ext y
      exact J.apply_symm_apply y
    ext x
    exact J.symm_apply_apply x
  choose! B hB using he
  refine ⟨B, IsBigO.of_bound C ?_, hc.mono fun t ht => (hB t ht).2⟩
  filter_upwards [hc] with t ht
  simpa only [norm_one, mul_one] using (hB t ht).1

theorem right (h : Nondegenerate l A) (hdim : Module.finrank ℝ F = Module.finrank ℝ G)
    (hA : BoundedCoeff l A) :
    ∃ B : Family ι E (G →L[ℝ] F), BoundedCoeff l B ∧ IsIdentity l (A ⋄ B) := by
  obtain ⟨B, hB, he⟩ := h.constant hdim
  let L : (F →L[ℝ] G) →L[ℝ] (G →L[ℝ] F) →L[ℝ] G →L[ℝ] G :=
    ContinuousLinearMap.compL ℝ G F G
  let K : (G →L[ℝ] F) →L[ℝ] (G →L[ℝ] G) →L[ℝ] G →L[ℝ] F :=
    ContinuousLinearMap.compL ℝ G G F
  have hk := mapped (Y := (G →L[ℝ] G) →L[ℝ] G →L[ℝ] F) K hB
  refine ⟨inverse L A (fun t => K (B t)) (ContinuousLinearMap.id ℝ G),
    inverse_bounded L hA hk _, ?_⟩
  filter_upwards [he] with t ht n x
  refine inverse_diag L A (fun t => K (B t)) _ t ?_ n x
  intro Y
  ext y
  exact congrArg (fun U : G →L[ℝ] G => U (Y y)) ht.1

theorem left (h : Nondegenerate l A) (hdim : Module.finrank ℝ F = Module.finrank ℝ G)
    (hA : BoundedCoeff l A) :
    ∃ B : Family ι E (G →L[ℝ] F), BoundedCoeff l B ∧ IsIdentity l (B ⋄ A) := by
  obtain ⟨B, hB, he⟩ := h.constant hdim
  let L : (F →L[ℝ] G) →L[ℝ] (G →L[ℝ] F) →L[ℝ] F →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ F G F).flip
  let K : (G →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) →L[ℝ] G →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ G F F).flip
  have hk := mapped (Y := (F →L[ℝ] F) →L[ℝ] G →L[ℝ] F) K hB
  let M := inverse L A (fun t => K (B t)) (ContinuousLinearMap.id ℝ F)
  refine ⟨M, inverse_bounded L hA hk _, ?_⟩
  filter_upwards [he] with t ht n x
  have hl : ∀ Y, L (origin (A t)) (K (B t) Y) = Y := by
    intro Y
    ext y
    exact congrArg (fun U : F →L[ℝ] F => Y (U y)) ht.2
  refine Eq.trans ?_ (inverse_diag L A (fun t => K (B t)) _ t hl n x)
  rw [chain, diag, diag, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  rfl

end Nondegenerate
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
