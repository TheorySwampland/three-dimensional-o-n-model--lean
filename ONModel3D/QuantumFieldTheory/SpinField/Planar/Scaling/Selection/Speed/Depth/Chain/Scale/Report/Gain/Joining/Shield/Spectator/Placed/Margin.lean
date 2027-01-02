module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Fraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Avoid
import Mathlib.Tactic.Linarith

/-! Fit the actual compact exterior test into one fine grid. Use the distance to each occupied mother, regardless of holes in the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open MeasureTheory Filter Finset Critical Network Network.Flow
open Recovery.Strong.Magnetic (Window info)
open Letter.Period.Magnetic.Initial (Good Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point Config)
open Precision
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {m M N ℓ : ℕ} {d : ℝ}
    {O : Set (Point 2)} {V : Finset Site}

def Outside (V : Finset Site) (O : Set (Point 2)) : Prop :=
  ∀ x ∈ O, ∀ z ∈ V, 1/2 < ‖x - embed z‖

theorem Outside.margin (h : Outside V O) (f : Window O) :
    ∃ e > (0:ℝ), ∀ y ∈ tsupport ⇑f.val, ∀ i ∈ V, 1/2+e ≤ ‖y - embed i‖ := by
  by_cases hn : (tsupport ⇑f.val).Nonempty
  · have hi (i : ↥V) : ∃ e > (0:ℝ), ∀ y ∈ tsupport ⇑f.val, 1/2+e ≤ ‖y - embed i.val‖ := by
      obtain ⟨y,hy,hl⟩ := f.property.1.exists_isMinOn hn
        (show Continuous (fun y => ‖y - embed i.val‖) by fun_prop).continuousOn
      refine ⟨_,sub_pos.mpr (h y (f.property.2 hy) i.val i.property),fun x hx => ?_⟩
      rw [add_sub_cancel]
      exact hl hx
    choose e he hh using hi
    have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, a ≤ e i :=
      eventually_all.mpr fun i => (eventually_lt_nhds (he i)).filter_mono nhdsWithin_le_nhds
        |>.mono fun _ ht => ht.le
    obtain ⟨a,ha,h₀⟩ := (hu.and self_mem_nhdsWithin).exists
    exact ⟨a,h₀,fun y hy i hi =>
      (add_le_add le_rfl (ha ⟨i,hi⟩)).trans (hh ⟨i,hi⟩ y hy)⟩
  exact ⟨1,one_pos,fun y hy => (hn ⟨y,hy⟩).elim⟩

theorem encompass (V : Finset Site) (f : Window O) :
    ∃ M : ℕ, V ⊆ box M ∧ ∀ y ∈ tsupport ⇑f.val, ‖y‖ ≤ M := by
  obtain ⟨B,hB⟩ := f.property.1.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨L,hL⟩ := (V.finite_toSet.image (fun z => ‖z‖)).bddAbove
  obtain ⟨M,hM⟩ := exists_nat_ge (max B L)
  exact ⟨M,fun z hz => mem_box_norm.mpr
    ((hL (Set.mem_image_of_mem _ hz)).trans ((le_max_right _ _).trans hM)),
    fun y hy => (hB y hy).trans ((le_max_left _ _).trans hM)⟩

theorem border {M N : ℕ} (hM : V ⊆ box M) (hN : 2*M+1 < N) :
    ∃ hV : V ⊆ box N, ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N)
      ⟨x.val,hV x.property⟩‖ + (Recovery.Letter.Bump.mesh N).val / 2 ≤ 3/8 := by
  have ht : box M ⊆ box N := fun _ hx =>
    mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr (by omega)))
  refine ⟨fun _ hx => ht (hM hx),fun x => ?_⟩
  exact (Visit.border ht ⟨x.val,hM x.property⟩).trans
    ((Probe.small M hN).le.trans (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
