module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Clear

/-! A countable dense family of equatorial directions suffices for every protected middle graph. Choose the first usable direction measurably. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Spherical TopologicalSpace
open Spherical.Mixed (Graph)
open scoped Classical

variable {g : Graph} {D B : ℝ}

def direction (n : ℕ) := turn (denseSeq ℝ n)

theorem exists_direction (h : g.Protected D B) (hD : 2 ≤ D) (hB : 1 ≤ B)
    (hs : ∀ i, D * g.finalScale B i ≤ 1) :
    ∃ n, g.Clearance (D/2) B (direction n) := by
  let u := {t : ℝ | ∀ i, D/2 * g.finalScale B i < dist (g.point i) (-(turn t))}
  have ho : IsOpen u := by
    unfold u
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_const.dist continuous_turn.neg)
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ).exists_mem_open ho (clear h hD hB hs)
  exact ⟨n,fun i => (hn i).le⟩

def works (D B : ℝ) (n : ℕ) (g : Graph) :=
  g.Clearance (D/2) B (direction n) ∨ ∀ k, ¬ g.Clearance (D/2) B (direction k)

theorem some_works (D B : ℝ) (g : Graph) : ∃ n, works D B n g := by
  by_cases h : ∃ n, g.Clearance (D/2) B (direction n)
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr (not_exists.mp h)⟩

def common (D B : ℝ) (g : Graph) := direction (Nat.find (some_works D B g))

theorem norm_common (D B : ℝ) (g : Graph) : ‖common D B g‖ = 1 := norm_turn _

theorem zero_common (D B : ℝ) (g : Graph) : common D B g 3 = 0 := plane _

theorem measurable_common (D B : ℝ) : Measurable (common D B) := by
  refine Measurable.find (f := fun n (_ : Graph) => direction n) (fun _ => measurable_const)
    (p := works D B) ?_ (some_works D B)
  intro n
  have hm (k : ℕ) : MeasurableSet {g : Graph | g.Clearance (D/2) B (direction k)} :=
    Graph.measurable_clearance measurable_const _ _
  unfold works
  rw [Set.ofPred_or,Set.ofPred_forall]
  exact (hm n).union (.iInter fun k => (hm k).compl)

theorem common_clear (h : g.Protected D B) (hD : 2 ≤ D) (hB : 1 ≤ B)
    (hs : ∀ i, D * g.finalScale B i ≤ 1) :
    g.Clearance (D/2) B (common D B g) := by
  obtain ⟨n,hn⟩ := exists_direction h hD hB hs
  exact (Nat.find_spec (some_works D B g)).resolve_right fun ht => ht n hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
