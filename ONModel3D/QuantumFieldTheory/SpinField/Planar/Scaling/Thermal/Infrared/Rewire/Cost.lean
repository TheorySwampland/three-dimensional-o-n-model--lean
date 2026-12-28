module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Collar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch

/-! The two true-angle comparisons for heated free cubes. Both additive
errors are probabilities of four signed crossings on an explicitly
specified annulus of the punctured free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire

open Collision MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate.Angle (wall_nonempty)
open Stress.Fixed.Gap.Arm (window collar_family)
open Exclusion.Delete.Bond (Sample ae_sign signed_along)
open Exclusion.Colour (Leg)
open Delete (Loss Collar punctured)

variable {β C : ℝ} {t s L n : ℕ}

/-- The inner rim is always read first. The underlying spins are sampled in
the larger punctured volume and the bonds have their actual temperature. -/
def cost (β : ℝ) (t n r R : ℕ) : ℝ :=
  (Exclusion.Delete.Bond.law (fun _ => β) (punctured β t n)).toMeasure.real
    (four (annulus r R) (cubeWall (r+1)) (cubeWall R))

theorem cost_nonneg (β : ℝ) (t n r R : ℕ) : 0 ≤ cost β t n r R := measureReal_nonneg

theorem cost_le (β : ℝ) (t n r R : ℕ) : cost β t n r R ≤ 1 :=
  (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

private theorem swap {A U V : Finset Site} {ω : Sample}
    (hs : ∀ i e, ω.2 i e = true → 0 < (ω.1 e.1).val i * (ω.1 (target e)).val i)
    (h : ω ∈ four A U V) : ω ∈ four A V U := by
  refine mem_four.mpr fun k => ?_
  obtain ⟨x, hx, hσ, y, hy, he⟩ := mem_four.mp h k
  exact ⟨y, hy, (signed_along (k := k) hs he).mp hσ, x, hx, he.symm⟩

theorem swap_eq (β : ℝ) (ν : State) (A U V : Finset Site) :
    (Exclusion.Delete.Bond.law (fun _ => β) ν).toMeasure.real (four A U V) =
      (Exclusion.Delete.Bond.law (fun _ => β) ν).toMeasure.real (four A V U) := by
  apply measureReal_congr
  filter_upwards [ae_sign (fun _ => β) ν] with ω hs
  exact ⟨swap hs, swap hs⟩

theorem outer (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc : Collar β t L C)
    (hs : 4*t < s) (hL : s+1 < L) (hn : 4*L ≤ n) :
    Loss s (punctured β t (4*L)) (punctured β t n) (4*C^2) (cost β t (4*L) s L) := by
  have hh := (wall_nonempty (by omega : 1 ≤ L)).mono (rim (by omega : s < L) le_rfl)
  rw [cost, swap_eq]
  exact restore hβ hC (collar_family (by omega) hn) hc (outer_layout hs.le hL) hh
    (front_out (by omega) (4*t) n) (outer_wall hs (by omega))

theorem inner (hβ : 0 ≤ β) (hC : 0 ≤ C) (hp : Pinning β t C)
    (ht : 0 < t) (hs : 8*t+2 < s) (hn : s ≤ n) :
    Loss s (punctured β t n) (XY.freeLaw β (box n)) (4*C^2) (cost β t n (8*t) (s-1)) := by
  have hh := (wall_nonempty (by omega : 1 ≤ s-1)).mono (rim (by omega : 8*t < s-1) le_rfl)
  have hf := Stress.Fixed.Gap.Arm.Uncolored.Inner.family ht (le_refl (2*t)) (by omega : 4*(2*t) < n)
  simp only [window, show 4*(2*t) = 8*t by omega] at hf
  exact restore hβ hC hf (hp.2 n (by omega)) (inner_layout (by omega) (by omega)) hh
    (front_in (8*t) n) (inner_wall (by omega) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire
end
