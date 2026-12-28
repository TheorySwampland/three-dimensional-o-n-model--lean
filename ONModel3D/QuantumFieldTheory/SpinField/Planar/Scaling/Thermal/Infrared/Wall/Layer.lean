module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Endpoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Endpoint

/-! Heated inner and outer wall densities. The two endpoints and one
adjacent wall link are bounded by the same cut budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Wall
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {β C : ℝ}

section
variable (β)

/-- The density left by cutting just outside a wall. -/
def inside (o : ↥Ω) (p : ℕ) : (↥Ω → Circle) → ℝ :=
  marginal (layer Ω p) (induced β o (box (32*p)))

/-- The density left by cutting just inside a wall. -/
def outside (o : ↥Ω) (p : ℕ) : (↥Ω → Circle) → ℝ :=
  marginal (layer Ω p) (induced β o (Ω \ box (8*p)))

theorem inside_good (o : ↥Ω) (p : ℕ) : Good (inside β o p) :=
  (good_induced β o _).record _

theorem outside_good (o : ↥Ω) (p : ℕ) : Good (outside β o p) :=
  (good_induced β o _).record _

private theorem marginal_empty (o : ↥Ω) (D : Finset Site) (z : ↥Ω → Circle) :
    marginal (region Ω ∅) (induced β o D) z = 1 := by
  have hw := good_induced β o D
  rw [show region Ω ∅ = ∅ by ext; simp,marginal,pinned_empty hw.cont,
    div_self (total_pos hw.cont hw.pos).ne']

theorem inside_eq (o : ↥Ω) (hΩ : box (32*p) ⊆ Ω) :
    inside β o p = marginal (layer Ω p)
      (Tube.weight β o (Cut.edges (internalBonds Ω) (32*p))) := by
  funext x
  have he := marginal_cut β o hΩ (layer_subset (by omega : 16*p ≤ 32*p)) (Finset.empty_subset _) x
  rw [marginal_empty, mul_one, Finset.union_empty] at he
  exact he.symm

theorem outside_eq (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (16*p) ⊆ Ω) :
    outside β o p = marginal (layer Ω p)
      (Tube.weight β o (Cut.edges (internalBonds Ω) (8*p))) := by
  funext x
  have he := marginal_cut β o ((Angle.box_le_box (by omega : 8*p ≤ 16*p)).trans hΩ)
    (Finset.empty_subset _) (layer_outside hp hΩ) x
  rw [marginal_empty, one_mul, Finset.empty_union] at he
  exact he.symm

end

/-- The two cuts for consecutive walls are performed in the same free
volume, one of them in a graph with a previous deletion. -/
theorem Budget.link_estimate (h : Budget β C) (hC : 0 ≤ C) (o : ↥Ω)
    (hp : 1 ≤ p) (hΩ : box (16*(256*p)) ⊆ Ω) (x y : ↥Ω → Circle) :
    |link (induced β o Ω) (layer Ω p) (layer Ω (256*p))
      (inside β o p) (outside β o (256*p)) x y| ≤ C^2 := by
  have h₀ := (Angle.box_le_box (by omega : 8*(256*p) ≤ 16*(256*p))).trans hΩ
  refine link_bound (good_induced β o Ω) (inside_good β o p) (outside_good β o (256*p))
    (h.double hC o (by omega : 8 ≤ 32*p) h₀ (by omega) (layer_subset (by omega))
      (layer_outside (by omega) hΩ) ?_ ?_) x y
  · intro z hz
    rw [Thin.wall_norm hz]
    push_cast
    linarith
  · intro z hz
    rw [Thin.wall_norm hz]
    push_cast
    linarith

theorem Budget.first (h : Budget β C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (16*p) ⊆ Ω)
    {F : (↥Ω → Circle) → ℝ} (hf : Continuous F)
    (hF : DependsOn F (region Ω (box (2*p)) : Set ↥Ω)) (z : ↥Ω → Circle) :
    |endpoint (induced β o Ω) (layer Ω p) (outside β o p) F z| ≤
      C * Twist.average (induced β o (box (8*p))) (fun x => |F x|) := by
  have hs := Angle.box_le_box (by omega : 2*p ≤ 8*p)
  have h₀ := (Angle.box_le_box (by omega : 8*p ≤ 16*p)).trans hΩ
  have ht := layer_outside hp hΩ
  have hd : Disjoint (box (2*p)) (cubeWall (16*p)) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp (ht b)).2 (hs a)
  refine endpoint_le (good_induced β o Ω) (good_induced β o _) (outside_good β o p)
    (region_disjoint hd) hf hF (h.single o (by omega) h₀ hs ht ?_ ?_) z
  · intro x hx
    have hu := Critical.mem_box_norm.mp hx
    push_cast at hu ⊢
    linarith [Nat.cast_nonneg (α := ℝ) p]
  · intro x hx
    rw [Thin.wall_norm hx]
    push_cast
    linarith

theorem Budget.last (h : Budget β C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (32*p) ⊆ Ω)
    {G : (↥Ω → Circle) → ℝ} (hg : Continuous G)
    (hG : DependsOn G (region Ω (Ω \ box (96*p)) : Set ↥Ω)) (z : ↥Ω → Circle) :
    |endpoint (induced β o Ω) (layer Ω p) (inside β o p) G z| ≤
      C * Twist.average (induced β o (Ω \ box (32*p))) (fun x => |G x|) := by
  have hs := layer_subset (by omega : 16*p ≤ 32*p)
  have ht : Ω \ box (96*p) ⊆ Ω \ box (32*p) := by
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨ha,fun h => hb (Angle.box_le_box (by omega) h)⟩
  have hd : Disjoint (Ω \ box (96*p)) (cubeWall (16*p)) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp (ht a)).2 (hs b)
  refine endpoint_le (good_induced β o Ω) (good_induced β o _) (inside_good β o p)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
