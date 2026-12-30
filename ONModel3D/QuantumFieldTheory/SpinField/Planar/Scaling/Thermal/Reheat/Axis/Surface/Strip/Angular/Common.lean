module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Common
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Common

/-! The thermal one-step kernel depends only on a common local neighborhood in each period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular

open Set UniqueCFT.Entropy StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure Matrix
open CenterPlane hiding kernel
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row area area_plane agree hit flip_eq)
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Angular
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Surface.Plane.Speed.Mirror.Assembly renaming kernel → thermalKernel, expansion → thermalExpansion
open scoped Classical InnerProductSpace

variable (β : Length.Band)

variable {n : ℕ} {b d b' d' : ℕ+} {s : Finset Bit}

private theorem gate_value_local {x y : Row s} (B : Gate x y) {σ τ : SpinConfiguration 2}
    (h₀ : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), σ (place z) = τ (place z))
    (h₁ : ∀ z ∈ s.image Prod.fst, σ (place z + Pi.single 0 1) = τ (place z + Pi.single 0 1)) :
    Surface.Plane.Speed.Mirror.Block.value β B σ = Surface.Plane.Speed.Mirror.Block.value β B τ := by
  have hsite {p : Site} (hp : p ∈ area s) : ∃ z ∈ s.image Prod.fst, place z = p :=
    Finset.mem_image.mp (area_eq_image s ▸ hp)
  have he : σ ∈ hit x ↔ τ ∈ hit x := by
    apply agree _ x
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hsite hp
    exact h₀ z (subset_edgeNeighbourhood _ hz)
  by_cases hx : σ ∈ hit x
  · rw [Surface.Plane.Speed.Mirror.Block.value, Surface.Plane.Speed.Mirror.Block.value,
      indicator_of_mem hx, indicator_of_mem (he.mp hx)]
    simp only [Surface.Plane.Speed.Mirror.Block.factor]
    apply congrArg Complex.ofReal
    have hflat (ξ : SpinConfiguration 2) :
        flatWeight (β : ℝ) 0 (area s) B.rot (reflection 0 0 ξ) =
          flatWeight (β : ℝ) 0 (area s) B.rot ξ :=
      depends_flatWeight (β : ℝ) (area_plane s) B.rot (fun _ hp =>
        show flip 0 ξ _ = ξ _ from flip_plane 0 ξ hp)
    have hchanged (z : Sweep.Site) (hz : z ∈ edgeNeighbourhood (s.image Prod.fst)) :
        turn (area s) B.rot σ (place z) = turn (area s) B.rot τ (place z) := by
      simp only [CenterPlane.turn, h₀ z hz]
    have hflat' : flatWeight (β : ℝ) 0 (area s) B.rot σ = flatWeight (β : ℝ) 0 (area s) B.rot τ := by
      rw [flatWeight_apply, flatWeight_apply, local_flat_energy h₀, local_flat_energy hchanged]
    have hfront : front (β : ℝ) 0 (area s) B.rot σ = front (β : ℝ) 0 (area s) B.rot τ := by
      rw [front_apply, front_apply]
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨z, hz, rfl⟩ := hsite hp
      rw [normalWeight_apply, normalWeight_apply, h₀ z (subset_edgeNeighbourhood _ hz), h₁ z hz]
    rw [Surface.Bridge.sideFactor, Surface.Bridge.sideFactor, hflat, hflat, hflat', show reflection 0 0 σ = flip 0 σ from flip_eq σ,
      show reflection 0 0 τ = flip 0 τ from flip_eq τ, CenterPlane.flip_flip, CenterPlane.flip_flip, hfront]
  · rw [Surface.Plane.Speed.Mirror.Block.value, Surface.Plane.Speed.Mirror.Block.value,
      indicator_of_notMem hx, indicator_of_notMem (mt he.mpr hx)]

/-- A plane reading depends on the lower horizontal neighborhood and
on the spins immediately above its marked sites. -/
theorem kernel_local (M : Matrix (Row s) (Row s) ℂ) {σ τ : SpinConfiguration 2}
    (h₀ : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), σ (place z) = τ (place z))
    (h₁ : ∀ z ∈ s.image Prod.fst, σ (place z + Pi.single 0 1) = τ (place z + Pi.single 0 1)) :
    thermalKernel β M σ = thermalKernel β M τ := by
  unfold thermalKernel thermalExpansion
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg (M p.1 p.2 * ·) (gate_value_local β (gate p.1 p.2) h₀ h₁)

/-- A finite transfer ratio equals the whole-plane reading on any extension
of its two layers whose angular words are canonical. -/
theorem ratio_eq_kernel (a : Flat.Section b d) (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) {u v : Flat.Layer n b d} {σ : SpinConfiguration 2}
    (h₀ : ∀ z, σ (place z) = canonical n (u (sectionAt a z)))
    (h₁ : ∀ z, σ (place z + Pi.single 0 1) = canonical n (v (sectionAt a z))) :
    Chess.ratio (Strip.Flat.layer β n b d) (matrixPeriod (sectionAt a) hfit M) u v = thermalKernel β M σ := by
  let K := Strip.Flat.layer β n b d
  have hu (x y : Row s) : (unitPeriod (sectionAt a) hfit x y * K) u v =
      if hitPeriod (sectionAt a) hfit x u then K (writePeriod (sectionAt a) y u) v else 0 :=
    unitPeriod_mulVec (sectionAt a) hfit x y (fun w => K w v) u
  change Chess.ratio K (matrixPeriod (sectionAt a) hfit M) u v = _
  simp only [Chess.ratio, matrixPeriod, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, hu, ite_div, zero_div, thermalKernel,
    thermalExpansion, Equiv.refl_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (M x y * ·) ?_
  exact (value_layer_ratio β a (gate x y) hfit hq h₀ h₁).symm

/-- Transfer ratios through a common local neighborhood agree even when
the ambient periods and horizontal origins differ. -/
theorem ratio_common (a : Flat.Section b d) (a' : Flat.Section b' d')
    (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (hq' : Set.InjOn (sectionAt a') (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) {u v : Flat.Layer n b d} {u' v' : Flat.Layer n b' d'}
    (hu : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), u (sectionAt a z) = u' (sectionAt a' z))
    (hv : ∀ z ∈ s.image Prod.fst, v (sectionAt a z) = v' (sectionAt a' z)) :
    Chess.ratio (Strip.Flat.layer β n b d) (matrixPeriod (sectionAt a) hfit M) u v =
      Chess.ratio (Strip.Flat.layer β n b' d') (matrixPeriod (sectionAt a') hfit M) u' v' := by
  rw [ratio_eq_kernel β a hfit hq M (canonicalLayers_zero a u v) (canonicalLayers_one a u v),
    ratio_eq_kernel β a' hfit hq' M (canonicalLayers_zero a' u' v') (canonicalLayers_one a' u' v')]
  exact kernel_local β M
    (fun z hz => by rw [canonicalLayers_zero, canonicalLayers_zero, hu z hz])
    (fun z hz => by rw [canonicalLayers_one, canonicalLayers_one, hv z hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular
end
