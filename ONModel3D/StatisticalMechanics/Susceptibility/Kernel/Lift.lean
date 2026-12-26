module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.Normed.Group.Tannery

/-! Centered representatives of the cubic tori and summation along growing even sides.
Only the representative of a torus point contributes to the lifted sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter PhaseDiagram.Threshold PhaseDiagram.Decay.Radial
open scoped Topology

instance sideNonempty : Nonempty Side := ⟨⟨4, by decide⟩⟩

theorem tendsto_side : Tendsto (fun L : Side => L.val) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  let P : Side := ⟨2 * (n + 2), even_two_mul _, by omega⟩
  filter_upwards [eventually_ge_atTop P] with L hL
  exact le_trans (show n ≤ 2 * (n + 2) by omega) hL

theorem eventually_injOn (S : Finset Site) :
    ∀ᶠ L : Side in atTop, Set.InjOn (project L) (S : Set Site) :=
  eventually_injective (a := id) tendsto_side S

/-- The centered lift to the lattice, choosing the positive endpoint at the antipode. -/
def lift {L : Side} (z : Cube L) : Site := fun k => (z k).valMinAbs

theorem project_lift {L : Side} (z : Cube L) : project L (lift z) = z :=
  funext fun k => ZMod.coe_valMinAbs (z k)

theorem lift_injective (L : Side) : Function.Injective (lift (L := L)) :=
  Function.LeftInverse.injective (project_lift (L := L))

@[simp] theorem lift_zero (L : Side) : lift (0 : Cube L) = 0 := by
  funext k
  exact ZMod.valMinAbs_zero _

theorem lift_project {L : Side} {x : Site} (hx : 2 * rad x < L.val) :
    lift (project L x) = x := by
  funext k
  have hk := natAbs_le_rad x k
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by omega, by omega⟩

theorem eventually_lift_project (x : Site) :
    ∀ᶠ L : Side in atTop, lift (project L x) = x :=
  (tendsto_side.eventually (eventually_gt_atTop (2 * rad x))).mono fun _ => lift_project

/-- Dominated convergence between an increasing family of tori and the lattice. -/
theorem dominated {F : ∀ L : Side, Cube L → ℝ} {f b : Site → ℝ}
    (hs : Summable b) (hn : ∀ x, 0 ≤ b x)
    (ht : ∀ x, Tendsto (fun L => F L (project L x)) atTop (𝓝 (f x)))
    (hb : ∀ᶠ L in atTop, ∀ z, |F L z| ≤ b (lift z)) :
    Summable f ∧ Tendsto (fun L => ∑ z, F L z) atTop (𝓝 (∑' x, f x)) := by
  let g (L : Side) (x : Site) := if lift (project L x) = x then F L (project L x) else 0
  have hg (x : Site) : Tendsto (fun L => g L x) atTop (𝓝 (f x)) := by
    refine (ht x).congr' ?_
    filter_upwards [eventually_lift_project x] with L hL
    exact (ite_eq_left hL).symm
  have hgb : ∀ᶠ L in atTop, ∀ x, ‖g L x‖ ≤ b x := by
    filter_upwards [hb] with L hL x
    rw [Real.norm_eq_abs]
    unfold g
    split_ifs with hx
    · exact (hL (project L x)).trans_eq (congrArg b hx)
    · rw [abs_zero]
      exact hn x
  refine ⟨Summable.of_norm_bounded hs (fun x => le_of_tendsto (hg x).norm
    (hgb.mono fun _ hL => hL x)), ?_⟩
  refine (tendsto_tsum_of_dominated_convergence hs hg hgb).congr fun L => ?_
  have hr : Function.support (g L) ⊆ Set.range (lift (L := L)) := by
    intro x hx
    exact ⟨project L x, of_not_not fun h => hx (ite_eq_right h)⟩
  rw [← (lift_injective L).tsum_eq hr, tsum_fintype]
  simp [g, project_lift]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
