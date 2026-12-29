module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Trial.Definition
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.Linarith

/-! Around each noncolliding configuration choose disjoint closed
balls, small enough that their product remains in the given chart. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open Critical QFTInfra.Foundation
open scoped Topology


variable {U : Set (Point 2)} {n : ℕ} {g : Fin n → RealTest}

private theorem margin {S : Set (Config 2 n)} {z} (hz : z ∈ interior S)
    (hi : Function.Injective z) : ∃ r : ℝ, 0 < r ∧
      (∀ w : Config 2 n, (∀ i, dist (w i) (z i) ≤ r) → w ∈ S) ∧
      ∀ i j, i ≠ j → r+r < dist (z i) (z j) := by
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hd : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → r+r < dist (z i) (z j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    have hh := half_pos (dist_pos.mpr (hi.ne hij))
    exact (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh)).mono
      fun r h _ => by linarith only [show r < dist (z i) (z j)/2 from h]
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hh,h₁,h₂⟩ := (hd.and (hp.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hR)))).exists
  refine ⟨r,h₁,fun w hw => hr (Metric.mem_ball.mpr ?_),hh⟩
  exact (dist_pi_lt_iff hR).mpr fun i => (hw i).trans_lt h₂

theorem local_trial {S : Set (Config 2 n)} {z} (hz : z ∈ interior S) (hS : S ⊆ safe U n) :
    ∃ g : Fin n → RealTest, Trial U g ∧ tsupport (tensor g) ⊆ S ∧ tensor g z ≠ 0 := by
  have hi := (hS (interior_subset hz)).1
  obtain ⟨r,hr,hc,hd⟩ := margin hz hi
  let b (i : Fin n) : ContDiffBump (z i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g (i : Fin n) : RealTest := (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  have hg (i) : tsupport ⇑(g i) = Metric.closedBall (z i) r := (b i).tsupport_eq
  have ht : tsupport (tensor g) ⊆ S := fun _ hw => hc _ fun i =>
    Metric.mem_closedBall.mp ((hg i) ▸ tensor_support hw i)
  refine ⟨g,⟨fun i => (b i).hasCompactSupport,?_,?_⟩,ht,?_⟩
  · intro i x hx
    rw [hg] at hx
    have hw : Function.update z i x ∈ S := by
      refine hc _ fun j => ?_
      by_cases hij : j=i
      · subst j
        rw [Function.update_self]
        exact Metric.mem_closedBall.mp hx
      rw [Function.update_of_ne hij]
      exact (dist_self _).le.trans hr.le
    simpa only [Function.update_self] using (hS hw).2 i
  · intro i j hij
    rw [hg,hg]
    refine Set.disjoint_left.mpr fun w hw hw' => (hd i j hij).not_ge ?_
    exact (dist_triangle _ w _).trans (add_le_add
      (by rw [dist_comm]; exact Metric.mem_closedBall.mp hw) (Metric.mem_closedBall.mp hw'))
  · have hu (i) : g i (z i) = 1 := (b i).one_of_mem_closedBall
      (Metric.mem_closedBall_self (b i).rIn_pos.le)
    simp [tensor,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
