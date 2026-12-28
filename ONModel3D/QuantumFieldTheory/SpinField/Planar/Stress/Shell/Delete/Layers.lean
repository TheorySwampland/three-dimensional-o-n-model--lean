module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Inside

/-!
# A signed insertion during a remote bond deletion

The kernel between the central cut and the outer wall is the same
in the two graphs. Its conditional expectations therefore transport
by the ratio of the marginals on the wall and the remote test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

/-- A is the small observed box. B is cut out around it. K contains
the endpoints of that cut. T separates O from the remote test S. -/
structure Layers (A B K O T S : Finset Site) : Prop where
  box : A ⊆ B
  inside : B ⊆ O
  ring : K ⊆ O
  ends : cut B ⊆ internalBonds K
  away : Disjoint S O
  wall : Disjoint O T
  neighbors : neighborhood O ⊆ O ∪ T
  gap : Disjoint K (A ∪ (T ∪ S))

variable {K O : Finset Site} {d : ℝ}

theorem Layers.compare (h : Layers A B K O T S)
    (hO : O ⊆ Ω) (hD : D ⊆ internalBonds Ω) (hE : E ⊆ D)
    (hcore : internalBonds (O ∪ T) ⊆ E) (o : ↥Ω)
    (hd : 0 ≤ d) (hc : Angle.UniformCross Ω K (A ∪ (T ∪ S)) C)
    (hm : ∀ z, marginal (region Ω (T ∪ S)) (Tube.weight betaChi o D) z ≤
      (1 + d) * marginal (region Ω (T ∪ S)) (Tube.weight betaChi o E) z)
    (hk : ∀ z, marginal (region Ω K) (Tube.weight betaChi o (D \ cut B)) z ≤
      (1 + d) * marginal (region Ω K) (Tube.weight betaChi o (E \ cut B)) z)
    {F H : Table ↥Ω} (hf : Continuous F) (hr : Reads F (region Ω S))
    (hb : ∀ z, |F z| ≤ 1) (hh : Continuous H) (hs : Reads H (region Ω A)) :
    |average (Tube.weight betaChi o D) (fun z => F z * H z) -
      average (Tube.weight betaChi o E) (fun z => F z * H z)| ≤
      Real.exp (2 * C^2) * (average (induced betaChi o B) (fun z => |H z|) * (3 * d)) := by
  have hcE : internalBonds O ⊆ E := (internal_mono Finset.subset_union_left).trans hcore
  have hbE : internalBonds B ⊆ E := (internal_mono h.inside).trans hcE
  have hkE : cut B ⊆ E := h.ends.trans ((internal_mono h.ring).trans hcE)
  have hG := weight_reads (hkE.trans (hE.trans hD)) h.ends (-betaChi) o
  have ha := agrees_inside betaChi o hD hE h.wall h.neighbors hcore
  have ht : region Ω T ⊆ region Ω (T ∪ S) := region_mono Finset.subset_union_left
  have hsep : Disjoint (region Ω (T ∪ S)) (region Ω O) :=
    region_disjoint (Finset.disjoint_union_left.mpr ⟨h.wall.symm, h.away⟩)
  have hK (e : LatticeBond) (he : e ∈ E \ (E \ cut B)) : e.1 ∈ K ∧ target e ∈ K := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp he
    exact mem_internal.mp (h.ends (by_contra fun hn => h₂ (Finset.mem_sdiff.mpr ⟨h₁, hn⟩)))
  have hcut := Tube.marginal_upper_lattice (E := E \ cut B) o Finset.sdiff_subset
    (hE.trans hD) (U := K) hK h.gap hc
  rw [region_union Ω A] at hcut
  refine weighted (graph_pos _ _ _) (graph_pos _ _ _) (graph_pos _ _ _)
    (graph_pos _ _ _) (graph_pos _ _ _) (remove_weight (hkE.trans hE) _ o)
    (remove_weight hkE _ o) hd hm hG hk (Real.exp_pos _).le hcut hf hb hh hs
    (ratio_sub ha ht hsep hf (hr.mono (region_mono Finset.subset_union_right)) hh
      (hs.mono (region_mono (h.box.trans h.inside))))
    (ratio_shift ha ht hsep (graph_pos _ _ _).cont (hG.mono (region_mono h.ring)))
    (avg_nonneg (positive_graph _ _ _) (fun _ => abs_nonneg _)) ?_
  intro U hu hU
  exact after_cut (hE.trans hD) (h.inside.trans hO) hbE _ o hh.abs hu
    (fun a b he => congrArg abs ((hs.mono (region_mono h.box)) a b he))
    (hU.away (hsep.mono_right (region_mono h.inside)))

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
