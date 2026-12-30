module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Isometry.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Word
import Mathlib.Tactic.Ring

/-! Evaluate a thermal gate after any signed permutation of the
two transverse axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular

open Set UniqueCFT.Entropy StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure Matrix
open CenterPlane hiding kernel
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row area area_plane hit flip_eq)
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Angular
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Surface.Plane.Speed.Mirror.Assembly renaming kernel → thermalKernel, expansion → thermalExpansion
open scoped Classical InnerProductSpace

variable (β : Length.Band) {n : ℕ} {b d : ℕ+} {s : Finset Bit}

/-- A gate ratio computed after a signed permutation of the plane coordinates. -/
theorem value_layer_ratio_isometry (a : Flat.Section b d) (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool)
    {x y : Row s} (B : Gate x y) (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a ∘ changeSite e σ) (↑(edgeNeighbourhood (s.image Prod.fst))))
    {u v : Flat.Layer n b d} {ξ : SpinConfiguration 2}
    (h₀ : ∀ z, ξ (place z) = canonical n (u (sectionAt a (changeSite e σ z))))
    (h₁ : ∀ z, ξ (place z + Pi.single 0 1) = canonical n (v (sectionAt a (changeSite e σ z)))) :
    Surface.Plane.Speed.Mirror.Block.value β B ξ = if hitPeriod (sectionAt a ∘ changeSite e σ) hfit x u then
      Strip.Flat.layer β n b d (writePeriod (sectionAt a ∘ changeSite e σ) y u) v / Strip.Flat.layer β n b d u v else 0 := by
  let q := sectionAt a ∘ changeSite e σ
  have hsource := hitPeriod_iff_hit q hfit x h₀
  by_cases hx : ξ ∈ hit x
  · rw [ite_eq_left (hsource.mpr hx), Surface.Plane.Speed.Mirror.Block.value,
      indicator_of_mem hx, layer_ratio]
    let w := writePeriod q y u
    have hw (z : Sweep.Site) (hz : z ∈ edgeNeighbourhood (s.image Prod.fst)) :
        B.change ξ (place z) = canonical n (w (q z)) :=
      change_period q B hfit hx h₀ z fun z' hz' he =>
        hq (subset_edgeNeighbourhood _ hz') hz he
    have hoff (i : Flat.Section b d) (hi : i ∉ (s.image Prod.fst).image q) :
        (canonical n ∘ w) i = (canonical n ∘ u) i := by
      apply congrArg (canonical n)
      exact writePeriod_off q y u i fun z hz he => hi (Finset.mem_image.mpr ⟨z, hz, he⟩)
    have hav := horizontal_change_oriented q e σ (sectionAt_change_step a e σ) hq
      (u := canonical n ∘ u) (w := canonical n ∘ w) h₀ hw hoff
    have hv := vertical_change_address q (hq.mono (subset_edgeNeighbourhood _))
      (u := canonical n ∘ u) (w := canonical n ∘ w) (v := canonical n ∘ v)
      h₀ (fun z hz => hw z (subset_edgeNeighbourhood _ hz)) h₁ hoff
    have hn :
        (∑ z ∈ area s, ⟪(rotateSpin (B.rot z) (ξ z)).val - (ξ z).val,
          (ξ (z + Pi.single 0 1)).val⟫_ℝ) =
          verticalEnergy (canonical n ∘ w) (canonical n ∘ v) -
            verticalEnergy (canonical n ∘ u) (canonical n ∘ v) := by
      rw [← hv]
      apply Finset.sum_congr rfl
      intro z hz
      rw [Gate.change, CenterPlane.turn, ite_eq_left hz]
    have href : reflection 0 0 ξ = flip 0 ξ := flip_eq ξ
    have hflat : flatWeight (β : ℝ) 0 (area s) B.rot (reflection 0 0 ξ) =
        flatWeight (β : ℝ) 0 (area s) B.rot ξ := by
      apply depends_flatWeight (β : ℝ) (area_plane s) B.rot
      intro z hz
      rw [href, flip_plane 0 ξ hz]
    rw [Surface.Plane.Speed.Mirror.Block.factor, Surface.Bridge.sideFactor, hflat, href, CenterPlane.flip_flip, flatWeight_apply, ← Real.exp_half,
      front_exp, ← Real.exp_add, hn]
    change (↑(Real.exp (((β : ℝ) * (energy 2 (flatBonds 0 (area s)) (B.change ξ) -
      energy 2 (flatBonds 0 (area s)) ξ)) / 2 + _)) : ℂ) = _
    rw [hav]
    congr 2
    ring
  · rw [ite_eq_right (mt hsource.mp hx), Surface.Plane.Speed.Mirror.Block.value,
      indicator_of_notMem hx]

/-- The signed and permuted address of the plane leaves the local matrix
reading unchanged when evaluated on its corresponding canonical layers. -/
theorem ratio_eq_kernel_isometry (a : Flat.Section b d) (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool)
    (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a ∘ changeSite e σ) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) {u v : Flat.Layer n b d} {ξ : SpinConfiguration 2}
    (h₀ : ∀ z, ξ (place z) = canonical n (u (sectionAt a (changeSite e σ z))))
    (h₁ : ∀ z, ξ (place z + Pi.single 0 1) = canonical n (v (sectionAt a (changeSite e σ z)))) :
    Chess.ratio (Strip.Flat.layer β n b d) (matrixPeriod (sectionAt a ∘ changeSite e σ) hfit M) u v =
      thermalKernel β M ξ := by
  let K := Strip.Flat.layer β n b d
  let q := sectionAt a ∘ changeSite e σ
  have hu (x y : Row s) : (unitPeriod q hfit x y * K) u v =
      if hitPeriod q hfit x u then K (writePeriod q y u) v else 0 :=
    unitPeriod_mulVec q hfit x y (fun w => K w v) u
  change Chess.ratio K (matrixPeriod q hfit M) u v = _
  simp only [Chess.ratio, matrixPeriod, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, hu, ite_div, zero_div, thermalKernel,
    thermalExpansion, Equiv.refl_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (M x y * ·) ?_
  exact (value_layer_ratio_isometry β a e σ (gate x y) hfit hq h₀ h₁).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular
end
