module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Word
import Mathlib.Tactic.Ring

/-! Translate the exact finite thermal transfer ratio into a whole-plane matrix kernel. -/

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

open Cylinder.High (Torus)
open Planar.Recovery.Plane.Sheet.Mirror.Time (translate)

variable {n : ℕ} {b d : ℕ+}

private theorem half_exponential (u : Flat.Layer n b d) :
    Kernel.half (B := Flat.Section b d) (β : ℝ) (canonical n) (· + (1, 0)) (· + (0, 1)) u =
      Real.exp (((β : ℝ) / 2) * horizontal (canonical n ∘ u)) := by
  simp only [Kernel.half, Kernel.bond, ← Real.exp_add, ← mul_add, ← Real.exp_sum,
    ← Finset.mul_sum, horizontal, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  rfl

private theorem vertical_exponential (u v : Flat.Layer n b d) :
    Kernel.vertical (β : ℝ) (canonical n) u v =
      Real.exp ((β : ℝ) * verticalEnergy (canonical n ∘ u) (canonical n ∘ v)) := by
  simp only [Kernel.vertical, Kernel.bond, ← Real.exp_sum, ← Finset.mul_sum, verticalEnergy,
    Function.comp_apply]

private theorem layer_ratio (u w v : Flat.Layer n b d) :
    Strip.Flat.layer β n b d w v / Strip.Flat.layer β n b d u v =
      (Real.exp ((β : ℝ) / 2 * (horizontal (canonical n ∘ w) - horizontal (canonical n ∘ u)) +
        (β : ℝ) * (verticalEnergy (canonical n ∘ w) (canonical n ∘ v) -
          verticalEnergy (canonical n ∘ u) (canonical n ∘ v))) : ℂ) := by
  simp only [Strip.Flat.layer, Kernel.complexTransfer, Matrix.map_apply, Kernel.transfer, half_exponential,
    vertical_exponential, ← Real.exp_add, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  let _ : DecidableEq (Flat.Section b d) := fun _ _ => Classical.propDecidable _
  have hc : (Fintype.card (Flat.Layer n b d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ (inv_ne_zero hc), ← Real.exp_sub]
  congr 1
  ring

/-- The value of a finite gate equals the ratio of transfer entries for
the original and written bottom records, on the source event. -/
theorem value_layer_ratio (a : Flat.Section b d) {s : Finset Bit} {x y : Row s}
    (B : Gate x y) (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    {u v : Flat.Layer n b d} {σ : SpinConfiguration 2}
    (h₀ : ∀ z, σ (place z) = canonical n (u (sectionAt a z)))
    (h₁ : ∀ z, σ (place z + Pi.single 0 1) = canonical n (v (sectionAt a z))) :
    Surface.Plane.Speed.Mirror.Block.value β B σ = if hitPeriod (sectionAt a) hfit x u then
      Strip.Flat.layer β n b d (writePeriod (sectionAt a) y u) v / Strip.Flat.layer β n b d u v else 0 := by
  classical
  have hsource := hitPeriod_iff_hit (sectionAt a) hfit x h₀
  by_cases hx : σ ∈ hit x
  · rw [ite_eq_left (hsource.mpr hx), Surface.Plane.Speed.Mirror.Block.value,
      indicator_of_mem hx, layer_ratio]
    let w := writePeriod (sectionAt a) y u
    have hw (z : Sweep.Site) (hz : z ∈ edgeNeighbourhood (s.image Prod.fst)) :
        B.change σ (place z) = canonical n (w (sectionAt a z)) :=
      change_period (sectionAt a) B hfit hx h₀ z fun z' hz' he =>
        hq (subset_edgeNeighbourhood _ hz') hz he
    have hoff (i : Flat.Section b d) (hi : i ∉ (s.image Prod.fst).image (sectionAt a)) :
        (canonical n ∘ w) i = (canonical n ∘ u) i := by
      apply congrArg (canonical n)
      exact writePeriod_off (sectionAt a) y u i fun z hz he => hi
        (Finset.mem_image.mpr ⟨z, hz, he⟩)
    have hav := horizontal_change a hq (u := canonical n ∘ u) (w := canonical n ∘ w) h₀ hw hoff
    have hv := vertical_change a (hq.mono (subset_edgeNeighbourhood _))
      (u := canonical n ∘ u) (w := canonical n ∘ w) (v := canonical n ∘ v) h₀
      (fun z hz => hw z (subset_edgeNeighbourhood _ hz)) h₁ hoff
    have hn :
        (∑ z ∈ area s, ⟪(rotateSpin (B.rot z) (σ z)).val - (σ z).val,
          (σ (z + Pi.single 0 1)).val⟫_ℝ) =
          verticalEnergy (canonical n ∘ w) (canonical n ∘ v) -
            verticalEnergy (canonical n ∘ u) (canonical n ∘ v) := by
      rw [← hv]
      apply Finset.sum_congr rfl
      intro z hz
      rw [Gate.change, CenterPlane.turn, ite_eq_left hz]
    have href : reflection 0 0 σ = flip 0 σ := flip_eq σ
    have hflat : flatWeight (β : ℝ) 0 (area s) B.rot (reflection 0 0 σ) =
        flatWeight (β : ℝ) 0 (area s) B.rot σ := by
      apply depends_flatWeight (β : ℝ) (area_plane s) B.rot
      intro z hz
      rw [href, flip_plane 0 σ hz]
    rw [Surface.Plane.Speed.Mirror.Block.factor, Surface.Bridge.sideFactor, hflat, href, CenterPlane.flip_flip, flatWeight_apply, ← Real.exp_half,
      front_exp, ← Real.exp_add, hn]
    change (↑(Real.exp (((β : ℝ) * (energy 2 (flatBonds 0 (area s)) (B.change σ) -
      energy 2 (flatBonds 0 (area s)) σ)) / 2 + _)) : ℂ) = _
    rw [hav]
    congr 2
    ring
  · rw [ite_eq_right (mt hsource.mp hx), Surface.Plane.Speed.Mirror.Block.value,
      indicator_of_notMem hx]

variable {n : ℕ} {L b d : ℕ+} {s : Finset Bit}

/-- With a translated horizontal section, the ratio is the translated
reading of the same matrix on the corresponding periodic configuration. -/
theorem ratio_matrixPeriod_word (a : Flat.Section b d)
    (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) (u : Torus L b d → Bits n) (t : ℤ) :
    Chess.ratio (Strip.Flat.layer β n b d) (matrixPeriod (sectionAt a) hfit M)
        (Cycle.row u (t : ZMod L.val)) (Cycle.row u ((t : ZMod L.val) + 1)) =
      translate t (thermalKernel β M)
        (extendPeriod (Cylinder.High.box L b d) (fun p => canonical n (u (p.1, p.2 + a)))) := by
  let U := Cycle.row u (t : ZMod L.val)
  let V := Cycle.row u ((t : ZMod L.val) + 1)
  let ω := shift (Pi.single 0 t)
    (extendPeriod (Cylinder.High.box L b d) (fun p => canonical n (u (p.1, p.2 + a))))
  have hs (m : ℤ) : Cylinder.High.box L b d (Pi.single 0 m) = ((m : ZMod L.val), 0) := by
    let z : Site := Pi.single 0 m
    change ((z 0 : ZMod L.val), ((z 1 : ZMod b.val), (z 2 : ZMod d.val))) = _
    simp [z]
  have hp (z : Sweep.Site) : Cylinder.High.box L b d (place z) = (0, sectionAt 0 z) := by
    simp [Cylinder.High.box, place, sectionAt]
  have h₀ (z : Sweep.Site) : ω (place z) = canonical n (U (sectionAt a z)) := by
    simp [ω, shift, extendPeriod, hs, hp, U, Cycle.row, sectionAt]
  have h₁ (z : Sweep.Site) :
      ω (place z + Pi.single 0 1) = canonical n (V (sectionAt a z)) := by
    simp [ω, shift, extendPeriod, hs, hp, V, Cycle.row, sectionAt]
  let K := Strip.Flat.layer β n b d
  have hu (x y : Row s) : (unitPeriod (sectionAt a) hfit x y * K) U V =
      if hitPeriod (sectionAt a) hfit x U then K (writePeriod (sectionAt a) y U) V else 0 :=
    unitPeriod_mulVec (sectionAt a) hfit x y (fun w => K w V) U
  change Chess.ratio K (matrixPeriod (sectionAt a) hfit M) U V = thermalKernel β M ω
  simp only [Chess.ratio, matrixPeriod, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, hu, ite_div, zero_div, thermalKernel,
    thermalExpansion, Equiv.refl_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (M x y * ·) ?_
  exact (value_layer_ratio β a (gate x y) hfit hq h₀ h₁).symm

/-- At the unshifted section the finite ratio is exactly the canonical torus reading. -/
theorem ratio_matrixPeriod_word_zero (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt (0 : Flat.Section b d)) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) (u : Torus L b d → Bits n) (t : ℤ) :
    Chess.ratio (Strip.Flat.layer β n b d) (matrixPeriod (sectionAt (0 : Flat.Section b d)) hfit M)
        (Cycle.row u (t : ZMod L.val)) (Cycle.row u ((t : ZMod L.val) + 1)) =
      translate t (thermalKernel β M) (extendPeriod (Cylinder.High.box L b d) (canonical n ∘ u)) := by
  have he : (fun p : Torus L b d => canonical n (u (p.1, p.2 + 0))) = canonical n ∘ u := by
    funext p
    rcases p with ⟨j, i⟩
    simp
  rw [← he]
  exact ratio_matrixPeriod_word β 0 hfit hq M u t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular
end
