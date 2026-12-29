module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Word

/-! # The local one-step reading shared by two periodic sections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open Set UniqueCFT.Entropy StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure Matrix
open CenterPlane hiding kernel
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row area area_plane agree hit sideFactor flip_eq)
open Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Recovery.Plane.Sheet.Mirror.Assembly (kernel expansion)
open NonGaussian (betaChi)
open scoped Classical

variable {n : ℕ} {b d b' d' : ℕ+} {s : Finset Bit}

private theorem local_flat_energy {σ τ : SpinConfiguration 2}
    (h : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), σ (place z) = τ (place z)) :
    energy 2 (flatBonds 0 (area s)) σ = energy 2 (flatBonds 0 (area s)) τ := by
  rw [energy_apply, energy_apply, sum_flatBonds, sum_flatBonds]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z hz => ?_
  simp only [bondValue_apply, target, ← place_step, h z (edgeStart_mem_neighbourhood hz),
    h (z + edgeStep j) (edgeEnd_mem_neighbourhood hz)]

private theorem gate_value_local {x y : Row s} (B : Gate x y) {σ τ : SpinConfiguration 2}
    (h₀ : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), σ (place z) = τ (place z))
    (h₁ : ∀ z ∈ s.image Prod.fst, σ (place z + Pi.single 0 1) = τ (place z + Pi.single 0 1)) :
    Recovery.Plane.Sheet.Mirror.Block.value B σ = Recovery.Plane.Sheet.Mirror.Block.value B τ := by
  have hsite {p : Site} (hp : p ∈ area s) : ∃ z ∈ s.image Prod.fst, place z = p :=
    Finset.mem_image.mp (area_eq_image s ▸ hp)
  have he : σ ∈ hit x ↔ τ ∈ hit x := by
    apply agree _ x
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hsite hp
    exact h₀ z (subset_edgeNeighbourhood _ hz)
  by_cases hx : σ ∈ hit x
  · rw [Recovery.Plane.Sheet.Mirror.Block.value, Recovery.Plane.Sheet.Mirror.Block.value,
      indicator_of_mem hx, indicator_of_mem (he.mp hx)]
    simp only [Gate.factor]
    apply congrArg Complex.ofReal
    have hflat (ξ : SpinConfiguration 2) :
        flatWeight betaChi 0 (area s) B.rot (reflection 0 0 ξ) =
          flatWeight betaChi 0 (area s) B.rot ξ :=
      depends_flatWeight betaChi (area_plane s) B.rot (fun _ hp =>
        show flip 0 ξ _ = ξ _ from flip_plane 0 ξ hp)
    have hchanged (z : Sweep.Site) (hz : z ∈ edgeNeighbourhood (s.image Prod.fst)) :
        turn (area s) B.rot σ (place z) = turn (area s) B.rot τ (place z) := by
      simp only [CenterPlane.turn, h₀ z hz]
    have hflat' : flatWeight betaChi 0 (area s) B.rot σ = flatWeight betaChi 0 (area s) B.rot τ := by
      rw [flatWeight_apply, flatWeight_apply, local_flat_energy h₀, local_flat_energy hchanged]
    have hfront : front betaChi 0 (area s) B.rot σ = front betaChi 0 (area s) B.rot τ := by
      rw [front_apply, front_apply]
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨z, hz, rfl⟩ := hsite hp
      rw [normalWeight_apply, normalWeight_apply, h₀ z (subset_edgeNeighbourhood _ hz), h₁ z hz]
    rw [sideFactor, sideFactor, hflat, hflat, hflat', show reflection 0 0 σ = flip 0 σ from flip_eq σ,
      show reflection 0 0 τ = flip 0 τ from flip_eq τ, CenterPlane.flip_flip, CenterPlane.flip_flip, hfront]
  · rw [Recovery.Plane.Sheet.Mirror.Block.value, Recovery.Plane.Sheet.Mirror.Block.value,
      indicator_of_notMem hx, indicator_of_notMem (mt he.mpr hx)]

/-- A plane reading depends on the lower horizontal neighborhood and
on the spins immediately above its marked sites. -/
theorem kernel_local (M : Matrix (Row s) (Row s) ℂ) {σ τ : SpinConfiguration 2}
    (h₀ : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), σ (place z) = τ (place z))
    (h₁ : ∀ z ∈ s.image Prod.fst, σ (place z + Pi.single 0 1) = τ (place z + Pi.single 0 1)) :
    kernel M σ = kernel M τ := by
  unfold kernel expansion
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg (M p.1 p.2 * ·) (gate_value_local (gate p.1 p.2) h₀ h₁)

/-- A finite transfer ratio equals the whole-plane reading on any extension
of its two layers whose angular words are canonical. -/
theorem ratio_eq_kernel (a : Flat.Section b d) (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) {u v : Flat.Layer n b d} {σ : SpinConfiguration 2}
    (h₀ : ∀ z, σ (place z) = canonical n (u (sectionAt a z)))
    (h₁ : ∀ z, σ (place z + Pi.single 0 1) = canonical n (v (sectionAt a z))) :
    Chess.ratio (Flat.layer n b d) (matrixPeriod (sectionAt a) hfit M) u v = kernel M σ := by
  let K := Flat.layer n b d
  have hu (x y : Row s) : (unitPeriod (sectionAt a) hfit x y * K) u v =
      if hitPeriod (sectionAt a) hfit x u then K (writePeriod (sectionAt a) y u) v else 0 :=
    unitPeriod_mulVec (sectionAt a) hfit x y (fun w => K w v) u
  change Chess.ratio K (matrixPeriod (sectionAt a) hfit M) u v = _
  simp only [Chess.ratio, matrixPeriod, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, hu, ite_div, zero_div, kernel,
    expansion, Equiv.refl_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (M x y * ·) ?_
  exact (value_layer_ratio a (gate x y) hfit hq h₀ h₁).symm

/-- Extend two finite periodic layers to a spin field for a time-zero reading. -/
def canonicalLayers (a : Flat.Section b d) (u v : Flat.Layer n b d) : SpinConfiguration 2 :=
  fun p => canonical n ((if p 0 = 0 then u else v) (sectionAt a ![p 1, p 2]))

theorem canonicalLayers_zero (a : Flat.Section b d) (u v : Flat.Layer n b d) (z : Sweep.Site) :
    canonicalLayers a u v (place z) = canonical n (u (sectionAt a z)) := by
  have hz : ![z 0, z 1] = z := by
    funext j
    fin_cases j <;> rfl
  simp [canonicalLayers, place, hz]

theorem canonicalLayers_one (a : Flat.Section b d) (u v : Flat.Layer n b d) (z : Sweep.Site) :
    canonicalLayers a u v (place z + Pi.single 0 1) = canonical n (v (sectionAt a z)) := by
  have hz : ![z 0, z 1] = z := by
    funext j
    fin_cases j <;> rfl
  simp [canonicalLayers, place, hz]

/-- Transfer ratios through a common local neighborhood agree even when
the ambient periods and horizontal origins differ. -/
theorem ratio_common (a : Flat.Section b d) (a' : Flat.Section b' d')
    (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (hq' : Set.InjOn (sectionAt a') (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) {u v : Flat.Layer n b d} {u' v' : Flat.Layer n b' d'}
    (hu : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst), u (sectionAt a z) = u' (sectionAt a' z))
    (hv : ∀ z ∈ s.image Prod.fst, v (sectionAt a z) = v' (sectionAt a' z)) :
    Chess.ratio (Flat.layer n b d) (matrixPeriod (sectionAt a) hfit M) u v =
      Chess.ratio (Flat.layer n b' d') (matrixPeriod (sectionAt a') hfit M) u' v' := by
  rw [ratio_eq_kernel a hfit hq M (canonicalLayers_zero a u v) (canonicalLayers_one a u v),
    ratio_eq_kernel a' hfit hq' M (canonicalLayers_zero a' u' v') (canonicalLayers_one a' u' v')]
  exact kernel_local M
    (fun z hz => by rw [canonicalLayers_zero, canonicalLayers_zero, hu z hz])
    (fun z hz => by rw [canonicalLayers_one, canonicalLayers_one, hv z hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
