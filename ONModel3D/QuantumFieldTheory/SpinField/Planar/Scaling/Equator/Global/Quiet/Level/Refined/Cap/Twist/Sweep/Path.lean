module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Cost
import Mathlib.Tactic.Linarith

/-! A concentric monotone sweep clipped to a comparison disk.
Its lower part is present on the whole disk. Only the smaller
disk gains thickness, leaving a positive gap to the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep

open Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (frameCharge)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {A B D E F N P Q S T X Y : Set ℂ} {r t R d : ℝ} {p z : ℂ}

local notation "W" => planeNet G.net

def path (p : ℂ) (r d t : ℝ) :=
  (ball 0 1 ∩ ball p r) ∪ (ball 0 (1+t) ∩ ball p (r-d))

def retained (S : Set ℂ) (p : ℂ) (r d : ℝ) :=
  S ∩ (ball 0 1 ∪ ball p (r-d) ∪ (closedBall p r)ᶜ)

def band (p : ℂ) (r d : ℝ) :=
  (ball 0 (1+d) ∩ ball p (r-d)) \ closedBall 0 1

theorem path_open (p : ℂ) (r d t : ℝ) : IsOpen (path p r d t) :=
  (isOpen_ball.inter isOpen_ball).union (isOpen_ball.inter isOpen_ball)

theorem path_mono (p : ℂ) (r d : ℝ) : Monotone (path p r d) :=
  fun _ _ h => union_subset_union Subset.rfl (inter_subset_inter
    (ball_subset_ball (add_le_add_right h 1)) Subset.rfl)

theorem path_zero (p : ℂ) (r : ℝ) (hd : 0 ≤ d) :
    path p r d 0 = ball 0 1 ∩ ball p r := by
  rw [path,add_zero]
  exact union_eq_self_of_subset_right
    (inter_subset_inter Subset.rfl (ball_subset_ball (sub_le_self _ hd)))

theorem path_inside (p : ℂ) (r t : ℝ) (hd : 0 ≤ d) : path p r d t ⊆ ball p r :=
  union_subset inter_subset_right (inter_subset_right.trans
    (ball_subset_ball (sub_le_self _ hd)))

theorem path_apart (p : ℂ) (r t : ℝ) (hd : 0 ≤ d) :
    Disjoint (path p r d t) (exterior p r) :=
  disjoint_left.mpr fun _ hz hy => hy.2 (ball_subset_closedBall (path_inside _ _ _ hd hz))

theorem retained_open (hs : IsOpen S) (p : ℂ) (r d : ℝ) :
    IsOpen (retained S p r d) :=
  hs.inter ((isOpen_ball.union isOpen_ball).union isClosed_closedBall.isOpen_compl)

theorem retained_core (hr : 0 < r) (hd : 0 ≤ d) (hs : IsOpen S) (hb : S ⊆ ball 0 4)
    (h₁ : path p r d t ⊆ S) (h₂ : S ∩ ball p r ⊆ P)
    (h₃ : S ⊆ ball 0 (1+R)) (h₄ : X ⊆ path p r d R) :
    Core P (retained S p r d) X (path p r d t) (path p r d R) p r := by
  refine ⟨hr,retained_open hs _ _ _,inter_subset_left.trans hb,?_,
    fun z hz => h₂ ⟨hz.1.1,hz.2⟩,?_,h₄,path_inside _ _ _ hd⟩
  · intro z hz
    refine ⟨⟨h₁ hz,.inl ?_⟩,path_inside _ _ _ hd hz⟩
    exact hz.elim (fun h => .inl h.1) fun h => .inr h.2
  intro z hz
  rcases hz.1.2 with (ha|ha)|ha
  · exact .inl ⟨ha,hz.2⟩
  · exact .inr ⟨h₃ hz.1.1,ha⟩
  exact (ha (ball_subset_closedBall hz.2)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep
end
