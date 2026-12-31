module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Center
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.State
import ONModel3D.StatisticalMechanics.Cylinder.Typical.Prism
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Analysis.Normed.Group.Tannery

/-! Every fixed displacement eventually occurs in the central cell.
Extend the periodic summand by zero off that cell to pass from a
pointwise field-state limit to the lattice sum. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass.Fixed

open Filter
open FixedCenter.Large (prismMap)
open Stiffness.Slab (lift map_lift torusKernel fieldKernel)
open Susceptibility.Kernel (tendsto_state continuous_pair periodic_pair)
open scoped Topology

variable {N : ℕ+} {j : Fin N} {β h : ℝ}

theorem widths : Tendsto (fun L : ℕ+ => L.val) Shape.widths atTop :=
  tendsto_PNat_val_atTop_atTop.mono_left Shape.widths_le

theorem near (x : Site) : ∀ᶠ L in Shape.widths, Near L x :=
  eventually_all.mpr fun i => widths.eventually_gt_atTop (2 * (x i).natAbs)

theorem kernel (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (j : Fin N)
    (M : ℕ) [NeZero M] (x : Site) :
    Tendsto (fun L : ℕ+ => torusKernel 0 j β h (prismMap (M * L.val) L.val)
        (prismMap (M * L.val) L.val x)) Shape.widths (𝓝 (fieldKernel β 0 j h x)) :=
  (((continuous_pair j x).tendsto _).comp (tendsto_state (i := 0) hN hβ hh
    (p := fun L : ℕ+ => prismMap (M * L.val) L.val)
    (Typical.eventual_inj (NeZero.pos M) widths))).congr fun _ => periodic_pair _ _

theorem dominated (M : ℕ) [NeZero M] {F : ∀ L : ℕ+, Shape.Box L M → ℝ} {f b : Site → ℝ}
    (hs : Summable b) (hn : ∀ x, 0 ≤ b x)
    (ht : ∀ x, Tendsto (fun L : ℕ+ => F L (prismMap (M * L.val) L.val x))
      Shape.widths (𝓝 (f x)))
    (hb : ∀ L z, |F L z| ≤ b (lift z)) :
    Tendsto (fun L => ∑ z, F L z) Shape.widths (𝓝 (∑' x, f x)) := by
  let p := fun L : ℕ+ => prismMap (M * L.val) L.val
  let g (L : ℕ+) (x : Site) := if lift (p L x) = x then F L (p L x) else 0
  have hg (x : Site) : Tendsto (fun L => g L x) Shape.widths (𝓝 (f x)) := by
    refine (ht x).congr' ?_
    filter_upwards [near x] with L hL
    exact (ite_eq_left (hL.project M)).symm
  have hgb : ∀ᶠ L in Shape.widths, ∀ x, ‖g L x‖ ≤ b x := by
    refine Eventually.of_forall fun L x => ?_
    rw [Real.norm_eq_abs]
    unfold g
    split_ifs with hx
    · exact (hb L (p L x)).trans_eq (congrArg b hx)
    · rw [abs_zero]
      exact hn x
  refine (tendsto_tsum_of_dominated_convergence hs hg hgb).congr fun L => ?_
  have hi : Function.Injective (lift (L := M * L.val) (M := L.val)) :=
    Function.LeftInverse.injective map_lift
  have hr : Function.support (g L) ⊆ Set.range (lift (L := M * L.val) (M := L.val)) := by
    intro x hx
    exact ⟨p L x, of_not_not fun h => hx (ite_eq_right h)⟩
  rw [← hi.tsum_eq hr,tsum_fintype]
  simp [g,p,map_lift]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass.Fixed
