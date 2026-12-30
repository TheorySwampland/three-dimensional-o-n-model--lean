module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Axis.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Increasing circular conditions exhaust the straight condition.
Only arcs of negative curvature are needed for this limit, so the
original test remains disjoint along the approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis

open Metric Set Filter Biarc
open Strong.Hinge (arc axial arc_open)
open Strong.Opening (union_net open_matrix)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {a d B : ℝ} {f : Frame} {Y : Set ℂ}

def bend (f : Frame) (d u : ℝ) := arc (axial f) (-u) ∩ ball 0 d

theorem bend_zero (f : Frame) (d : ℝ) :
    bend f d 0 = arc (axial f) 0 ∩ ball 0 d := by rw [bend,neg_zero]

theorem bend_open (f : Frame) (d u : ℝ) : IsOpen (bend f d u) :=
  (arc_open _ _).inter isOpen_ball

theorem arc_mono (f : Frame) : Monotone (arc (axial f)) := by
  intro a b h z hz
  rw [form] at hz ⊢
  exact hz.trans_le (add_le_add (mul_le_mul_of_nonneg_right h (sq_nonneg _)) le_rfl)

theorem bend_anti (f : Frame) (d : ℝ) : Antitone (bend f d) :=
  fun _ _ h _ hx => ⟨arc_mono f (neg_le_neg h) hx.1,hx.2⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

local notation "M" => planeNet G.net

theorem recover (m : Seamless M) (f : Frame) (d : ℝ) (x : H) :
    ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      Inner x (fun n => join (M (bend f d (σ n))) (M (Cut.outer 0 d)))
        (join (M (bend f d 0)) (M (Cut.outer 0 d))) := by
  let σ := fun n : ℕ => 1/((n:ℝ)+1)
  have hs (n) : 0 < σ n := by unfold σ; positivity
  have ht : Tendsto σ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Antitone σ := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  let D := fun n => bend f d (σ n) ∪ Cut.outer 0 d
  have hn : Monotone D := fun _ _ h =>
    union_subset_union (bend_anti f d (hm h)) Subset.rfl
  have ho : IsOpen (Cut.outer 0 d) := isClosed_closedBall.isOpen_compl
  have he : ⋃ n, D n = bend f d 0 ∪ Cut.outer 0 d := by
    refine Subset.antisymm (iUnion_subset fun n =>
      union_subset_union (bend_anti f d (hs n).le) Subset.rfl) ?_
    rintro z (hz|hz)
    · have h₁ := (form f _ _).mp hz.1
      have h₂ := (ht.neg.mul_const (‖z‖^2)).add_const (2*z.im)
      obtain ⟨n,hu⟩ := (h₂.eventually_const_lt h₁).exists
      exact mem_iUnion.mpr ⟨n,Or.inl ⟨(form f _ _).mpr hu,hz.2⟩⟩
    exact mem_iUnion.mpr ⟨0,Or.inr hz⟩
  refine ⟨σ,hs,?_⟩
  have hi := (planeNet_openLimit G.net).inner m.planar.isotone hn
    (fun n => (bend_open f d _).union ho) he x
  simpa only [D,union_net m (bend_open f d _) ho] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis
end
