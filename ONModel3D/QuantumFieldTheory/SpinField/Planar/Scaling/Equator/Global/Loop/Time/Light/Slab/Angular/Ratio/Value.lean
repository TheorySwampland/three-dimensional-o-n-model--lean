module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Mask
import Mathlib.Tactic.Ring

/-! # A mirror block reading is the corresponding finite transfer ratio -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open Set UniqueCFT.Entropy StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure CenterPlane
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row area area_plane hit sideFactor flip_eq)
open Recovery.Plane.Sheet.Mirror (Gate reflection)
open NonGaussian (betaChi)
open scoped InnerProductSpace Classical

variable {n : ℕ} {b d : ℕ+}

private theorem half_exponential (u : Flat.Layer n b d) :
    Kernel.half (B := Flat.Section b d) betaChi (canonical n) (· + (1, 0)) (· + (0, 1)) u =
      Real.exp ((betaChi / 2) * horizontal (canonical n ∘ u)) := by
  simp only [Kernel.half, Kernel.bond, ← Real.exp_add, ← mul_add, ← Real.exp_sum,
    ← Finset.mul_sum, horizontal, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  rfl

private theorem vertical_exponential (u v : Flat.Layer n b d) :
    Kernel.vertical betaChi (canonical n) u v =
      Real.exp (betaChi * verticalEnergy (canonical n ∘ u) (canonical n ∘ v)) := by
  simp only [Kernel.vertical, Kernel.bond, ← Real.exp_sum, ← Finset.mul_sum, verticalEnergy,
    Function.comp_apply]

private theorem layer_ratio (u w v : Flat.Layer n b d) :
    Flat.layer n b d w v / Flat.layer n b d u v =
      (Real.exp (betaChi / 2 * (horizontal (canonical n ∘ w) - horizontal (canonical n ∘ u)) +
        betaChi * (verticalEnergy (canonical n ∘ w) (canonical n ∘ v) -
          verticalEnergy (canonical n ∘ u) (canonical n ∘ v))) : ℂ) := by
  simp only [Flat.layer, Kernel.complexTransfer, Matrix.map_apply, Kernel.transfer, half_exponential,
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
    Recovery.Plane.Sheet.Mirror.Block.value B σ = if hitPeriod (sectionAt a) hfit x u then
      Flat.layer n b d (writePeriod (sectionAt a) y u) v / Flat.layer n b d u v else 0 := by
  classical
  have hsource := hitPeriod_iff_hit (sectionAt a) hfit x h₀
  by_cases hx : σ ∈ hit x
  · rw [ite_eq_left (hsource.mpr hx), Recovery.Plane.Sheet.Mirror.Block.value,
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
    have hflat : flatWeight betaChi 0 (area s) B.rot (reflection 0 0 σ) =
        flatWeight betaChi 0 (area s) B.rot σ := by
      apply depends_flatWeight betaChi (area_plane s) B.rot
      intro z hz
      rw [href, flip_plane 0 σ hz]
    rw [Gate.factor, sideFactor, hflat, href, CenterPlane.flip_flip, flatWeight_apply, ← Real.exp_half,
      front_exp, ← Real.exp_add, hn]
    change (↑(Real.exp ((betaChi * (energy 2 (flatBonds 0 (area s)) (B.change σ) -
      energy 2 (flatBonds 0 (area s)) σ)) / 2 + _)) : ℂ) = _
    rw [hav]
    congr 2
    ring
  · rw [ite_eq_right (mt hsource.mp hx), Recovery.Plane.Sheet.Mirror.Block.value,
      indicator_of_notMem hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
