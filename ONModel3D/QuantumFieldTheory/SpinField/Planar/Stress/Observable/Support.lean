module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Equality
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.StatisticalMechanics.FixedCenter.Pin
import Mathlib.Topology.Instances.Matrix

/-!
# Full support in the inner cube

The finite free volume uses a fixed exterior filling. For continuous
functions supported inside the volume, almost everywhere equality
still gives pointwise equality on the entire configuration space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian StatisticalMechanics MeasureTheory Filter
open Construction (freeCube)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {n : ℕ} {c : Part} {U X Y : Observable} {L : Observable → Tensor}
  {d d' : SpinConfiguration 2 → Tensor}

theorem freeCube_local_eq {E : Type} [TopologicalSpace E] [T2Space E]
    {F G : SpinConfiguration 2 → E} (hF : Continuous F) (hG : Continuous G)
    (hf : DependsOn F (box n : Set Site)) (hg : DependsOn G (box n : Set Site))
    (hae : F =ᵐ[(freeCube n).toMeasure] G) : F = G := by
  let Λ := box (4 * n)
  let f := fillRegion Λ (exterior (N := 2) 0)
  let μ := (patternLaw (N := 2) betaChi Λ 0).toMeasure
  have hm : μ.IsOpenPosMeasure := FixedCenter.patternLaw_openPos _ _ _
  have hc : Continuous f := continuous_fill _ _
  rw [freeCube, volumeLaw, ProbabilityMeasure.toMeasure_map] at hae
  have he : (F ∘ f) =ᵐ[μ] (G ∘ f) :=
    ae_of_ae_map hc.aemeasurable (p := fun σ => F σ = G σ) hae
  have h := ((hF.comp hc).ae_eq_iff_eq μ (hG.comp hc)).mp he
  funext σ
  let η : Pattern 2 Λ := fun x => σ x.val
  have hs (x : Site) (hx : x ∈ (box n : Set Site)) : f η x = σ x := by
    have hxl : x ∈ Λ := Cut.box_subset (by omega : n ≤ 4 * n) hx
    exact dite_eq_left hxl
  exact (hf hs).symm.trans ((congrFun h η).trans (hg hs))

theorem freeCube_local_le (hX : Continuous X) (hY : Continuous Y)
    (hx : DependsOn X (box n : Set Site)) (hy : DependsOn Y (box n : Set Site))
    (hae : X ≤ᵐ[(freeCube n).toMeasure] Y) (σ : SpinConfiguration 2) : X σ ≤ Y σ := by
  have hd : DependsOn (fun τ => min (X τ) (Y τ)) (box n : Set Site) :=
    fun _ _ e => congrArg₂ min (hx e) (hy e)
  have he := freeCube_local_eq (hX.min hY) hX hd hx
    (hae.mono fun _ h => min_eq_left h)
  exact min_eq_left_iff.mp (congrFun he σ)

namespace IsWallDensity

theorem continuous_unique (h : IsWallDensity c L n d) (h' : IsWallDensity c L n d')
    (hd : Continuous d) (hd' : Continuous d') : d = d' :=
  freeCube_local_eq hd hd' (h.support.mono (predictionWall_subset _))
    (h'.support.mono (predictionWall_subset _)) (h.unique h')

theorem continuous_rotate (h : IsWallDensity c L n d) (hL : IsTensorDual c U L)
    (hd : Continuous d) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (σ : SpinConfiguration 2) :
    d (σ ∘ signedPermutation π (direction ∘ s)) =
      (cubeMatrix π s).transpose * d σ * cubeMatrix π s := by
  have hs := h.support.mono (predictionWall_subset n)
  refine congrFun (freeCube_local_eq (F := fun τ => d (τ ∘ signedPermutation π (direction ∘ s)))
    (G := fun τ => (cubeMatrix π s).transpose * d τ * cubeMatrix π s)
    (hd.comp (continuous_pi fun x => continuous_apply _))
    ((continuous_const.matrix_mul hd).matrix_mul continuous_const) ?_ ?_ (h.rotate hL π s)) σ
  · intro τ υ e
    exact hs fun x hx => e _ (signedPermutation_mem_box π s hx)
  · intro τ υ e
    exact congrArg (fun T => (cubeMatrix π s).transpose * T * cubeMatrix π s) (hs e)

end IsWallDensity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
