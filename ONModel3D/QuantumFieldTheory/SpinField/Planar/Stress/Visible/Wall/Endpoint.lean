module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Layer

/-! # One cut at each end of a chain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

private theorem two_flip {I : Type} [Fintype I] [DecidableEq I] {A B : Finset I}
    (hd : Disjoint A B) (W : (I → Circle) → ℝ) (x y : I → Circle) :
    two W A B x y = two W B A y x :=
  congrArg (· / ∫ z, W z ∂XY.product I) (joint_comm hd W x y)

theorem Budget.first (h : Budget C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (16*p) ⊆ Ω)
    {F : (↥Ω → Circle) → ℝ} (hf : Continuous F)
    (hF : DependsOn F (region Ω (box (2*p)) : Set ↥Ω)) (z : ↥Ω → Circle) :
    |endpoint (induced betaChi o Ω) (layer Ω p) (outside o p) F z| ≤
      C * Twist.average (induced betaChi o (box (8*p))) (fun x => |F x|) := by
  have hs := Angle.box_le_box (by omega : 2*p ≤ 8*p)
  have h₀ := (Angle.box_le_box (by omega : 8*p ≤ 16*p)).trans hΩ
  have ht := layer_outside hp hΩ
  have hd : Disjoint (box (2*p)) (cubeWall (16*p)) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp (ht b)).2 (hs a)
  refine endpoint_le (good_induced o Ω) (good_induced o _) (outside_good o p)
    (region_disjoint hd) hf hF (h.single o (by omega) h₀ hs ht ?_ ?_) z
  · intro x hx
    have hu := Critical.mem_box_norm.mp hx
    push_cast at hu ⊢
    linarith [Nat.cast_nonneg (α := ℝ) p]
  · intro x hx
    rw [Thin.wall_norm hx]
    push_cast
    linarith

theorem Budget.last (h : Budget C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (32*p) ⊆ Ω)
    {G : (↥Ω → Circle) → ℝ} (hg : Continuous G)
    (hG : DependsOn G (region Ω (Ω \ box (96*p)) : Set ↥Ω)) (z : ↥Ω → Circle) :
    |endpoint (induced betaChi o Ω) (layer Ω p) (inside o p) G z| ≤
      C * Twist.average (induced betaChi o (Ω \ box (32*p))) (fun x => |G x|) := by
  have hs := layer_subset (by omega : 16*p ≤ 32*p)
  have ht : Ω \ box (96*p) ⊆ Ω \ box (32*p) := by
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨ha,fun h => hb (Angle.box_le_box (by omega) h)⟩
  have hd : Disjoint (Ω \ box (96*p)) (cubeWall (16*p)) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp (ht a)).2 (hs b)
  refine endpoint_le (good_induced o Ω) (good_induced o _) (inside_good o p)
    (region_disjoint hd) hg hG ?_ z
  intro x y
  rw [two_flip (region_disjoint hd),mul_right_comm]
  refine h.single o (by omega) hΩ hs ht ?_ ?_ y x
  · intro u hu
    rw [Thin.wall_norm hu]
    push_cast
    linarith
  · intro u hu
    have he := (Finset.mem_sdiff.mp hu).2
    rw [Critical.mem_box_norm] at he
    push_cast at he ⊢
    linarith [Nat.cast_nonneg (α := ℝ) p]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
