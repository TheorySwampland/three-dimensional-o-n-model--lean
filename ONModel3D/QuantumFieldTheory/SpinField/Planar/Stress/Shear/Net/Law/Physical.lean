module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Majorant

/-! The continuum Palm plan is rooted exactly at the chosen physical
point. The frame and all height marks have the same public law as the
lattice plan. The within-cell lattice offset drops out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)

namespace Sensor

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M Δ : ℝ) (a : Spacing) (x : Point 2)

def position (g : SpinGroup 3) (i : Site) :=
  x + a.val • Grid.turn g (Grid.Net.relative k i)

def table (t : Grid.Net.Public H) : Table (Grid.Net.Index k M) :=
  Table.scalar (Grid.Net.origin k M) (fun i => Grid.turn t.2.1 (Grid.Net.relative k i))
    (fun i => sample W k hk t.2.1 (H.height t.2.2 i) none Δ a (position k a x t.2.1 i))
    (fun i b => sample W k hk t.2.1 (H.height t.2.2 i) (some b) Δ a (position k a x t.2.1 i))

theorem measurable_table : MeasurablePlan M (table W H k hk M Δ a x) := by
  have hg : Measurable fun t : Grid.Net.Public H => t.2.1 := measurable_fst.comp measurable_snd
  have hp (i : Site) : Measurable fun t : Grid.Net.Public H =>
      Grid.turn t.2.1 (Grid.Net.relative k i) :=
    Grid.continuous_turn.measurable.comp (hg.prodMk measurable_const)
  have hz (i : Site) : Measurable fun t : Grid.Net.Public H => position k a x t.2.1 i :=
    measurable_const.add ((hp i).const_smul a.val)
  have hh (i : Site) : Measurable fun t : Grid.Net.Public H => H.height t.2.2 i :=
    (H.measurable i).comp (measurable_snd.comp measurable_snd)
  have ha : Measurable fun _ : Grid.Net.Public H => a.val := measurable_const
  refine ⟨fun i => hp i, ?_, fun u => measurable_signal W k hk hg (hh u.1)
    (a := fun _ => a) ha (hz u.1) none Δ u.2,
    fun i b j => measurable_signal W k hk hg (hh i) (a := fun _ => a) ha (hz i) (some b) Δ j⟩
  intro n i
  simp only [Grid.Included,Table.layout,table,Table.scalar,← Grid.turn_sub,
    Geometry.interaction_radius, Grid.turn_radius]
  exact MeasurableSet.const _

theorem supported (hM : 1 ≤ M) (t : Grid.Net.Public H) :
    (table W H k hk M Δ a x t).Supported x (203*a.val*M) := by
  intro u
  let z := position k a x t.2.1 u.1
  let g := sample W k hk t.2.1 (H.height t.2.2 u.1) none Δ a z
  have he : tsupport ⇑g ⊆ Metric.closedBall z a.val := sample_support _ _ _ _ _ _ _ _ _
  refine inside_component u.2 (f := g) ((isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) he) ?_
  intro y hy
  have hj := he hy
  rw [Metric.mem_closedBall,dist_eq_norm] at hj
  have hz : ‖z-x‖ ≤ a.val * (100*M) := by
    unfold z position
    rw [add_sub_cancel_left,norm_smul, Real.norm_of_nonneg a.property.le]
    exact mul_le_mul_of_nonneg_left ((Collision.norm_le_radius _).trans
      ((Grid.Net.radial hk hM u.1 t.2.1).mp u.1.property)) a.property.le
  have hb := (norm_sub_le_norm_sub_add_norm_sub y z x).trans (add_le_add hj hz)
  refine lt_of_le_of_lt (Collision.Ring.radius_le_two_norm _) ?_
  have h₁ : 0 < a.val := a.property
  have h₂ : a.val ≤ a.val * M := le_mul_of_one_le_right h₁.le hM
  calc
    _ ≤ 2 * (a.val + a.val * (100*M)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ < 203 * a.val * M := by linarith only [h₁,h₂]

variable {Δ M} {μ : FieldLaw 2} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}

theorem design (hM : 1 ≤ M) (hm : RegularLaw μ) (hw : Reconstructs μ N J) (hd : Scales μ Δ) :
    Design μ (table W H k hk M Δ a x) x (203*a.val*M) (Signal.rate (bound W k μ))
      (max 2 (bound W k μ)) M where
  measurable := measurable_table _ _ _ _ _ _ _ _
  valid t := {
    rate := Signal.rate_pos _
    bound := one_le_two.trans (le_max_left ..)
    signal u := controlled W k hk t.2.1 (H.height t.2.2 u.1) none hm hw hd
      (H.range _ _) u.2 a (position k a x t.2.1 u.1)
    velocity i b j := controlled W k hk t.2.1 (H.height t.2.2 i) (some b) hm hw hd
      (H.range _ _) j a (position k a x t.2.1 i) }
  supported := supported W H k hk M Δ a x hM
  scale := hM
  origin t := by
    simp only [table,Table.scalar,Grid.Net.origin,Grid.Net.relative,
      show Grid.embed 0 = 0 by ext; simp [Grid.embed],smul_zero,Grid.turn_zero]
  colored _ := Table.colored_scalar _ _ _ _

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
