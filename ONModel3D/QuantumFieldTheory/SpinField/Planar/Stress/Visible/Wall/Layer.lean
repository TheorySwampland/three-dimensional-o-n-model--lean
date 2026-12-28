module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror

/-! # Complete walls with inner and outer free marginals -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

def layer (Ω : Finset Site) (p : ℕ) : Finset ↥Ω :=
  region Ω (cubeWall (16*p))

/-- The density left by cutting just outside a wall. -/
def inside (o : ↥Ω) (p : ℕ) : (↥Ω → Circle) → ℝ :=
  marginal (layer Ω p) (induced betaChi o (box (32*p)))

/-- The density left by cutting just inside a wall. -/
def outside (o : ↥Ω) (p : ℕ) : (↥Ω → Circle) → ℝ :=
  marginal (layer Ω p) (induced betaChi o (Ω \ box (8*p)))

theorem inside_good (o : ↥Ω) (p : ℕ) : Good (inside o p) :=
  (good_induced o _).record _

theorem outside_good (o : ↥Ω) (p : ℕ) : Good (outside o p) :=
  (good_induced o _).record _

theorem layer_subset {r : ℕ} (h : 16*p ≤ r) : cubeWall (16*p) ⊆ box r :=
  Finset.sdiff_subset.trans (Angle.box_le_box h)

theorem layer_outside (hp : 1 ≤ p) (hΩ : box (16*p) ⊆ Ω) :
    cubeWall (16*p) ⊆ Ω \ box (8*p) := by
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨hΩ (Finset.mem_sdiff.mp hx).1,
    fun h => (Finset.mem_sdiff.mp hx).2 (Angle.box_le_box (by omega) h)⟩

private theorem marginal_empty (o : ↥Ω) (D : Finset Site) (z : ↥Ω → Circle) :
    marginal (region Ω ∅) (induced betaChi o D) z = 1 := by
  have hw := good_induced o D
  rw [show region Ω ∅ = ∅ by ext; simp,marginal,pinned_empty hw.cont,
    div_self (total_pos hw.cont hw.pos).ne']

theorem inside_eq (o : ↥Ω) (hΩ : box (32*p) ⊆ Ω) :
    inside o p = marginal (layer Ω p)
      (Tube.weight betaChi o (Cut.edges (internalBonds Ω) (32*p))) := by
  funext x
  have he := marginal_cut o hΩ (layer_subset (by omega : 16*p ≤ 32*p)) (Finset.empty_subset _) x
  rw [marginal_empty, mul_one, Finset.union_empty] at he
  exact he.symm

theorem outside_eq (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (16*p) ⊆ Ω) :
    outside o p = marginal (layer Ω p)
      (Tube.weight betaChi o (Cut.edges (internalBonds Ω) (8*p))) := by
  funext x
  have he := marginal_cut o ((Angle.box_le_box (by omega : 8*p ≤ 16*p)).trans hΩ)
    (Finset.empty_subset _) (layer_outside hp hΩ) x
  rw [marginal_empty, one_mul, Finset.empty_union] at he
  exact he.symm

theorem layer_disjoint (Ω : Finset Site) (hp : 1 ≤ p) :
    Disjoint (layer Ω p) (layer Ω (256*p)) := by
  apply region_disjoint
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp h₂).2 (layer_subset (by omega) h₁)

/-- The two cuts for consecutive walls are performed in the same free
volume, one of them in a graph with a previous deletion. -/
theorem Budget.link_estimate (h : Budget C) (hC : 0 ≤ C) (o : ↥Ω)
    (hp : 1 ≤ p) (hΩ : box (16*(256*p)) ⊆ Ω) (x y : ↥Ω → Circle) :
    |link (induced betaChi o Ω) (layer Ω p) (layer Ω (256*p))
      (inside o p) (outside o (256*p)) x y| ≤ C^2 := by
  have h₀ := (Angle.box_le_box (by omega : 8*(256*p) ≤ 16*(256*p))).trans hΩ
  refine link_bound (good_induced o Ω) (inside_good o p) (outside_good o (256*p))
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
