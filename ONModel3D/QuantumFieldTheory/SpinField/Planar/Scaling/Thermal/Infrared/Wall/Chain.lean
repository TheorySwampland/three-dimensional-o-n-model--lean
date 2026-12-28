module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.MassBound

/-! The heated wall measures and transitions are represented by the
same finite angular coordinates. Their mass and kernel bounds are
uniform in the row and in the number of intervening walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Wall
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {β C : ℝ}

variable (β) in
private theorem reverse_ratio (o : ↥Ω) (hr : 1 ≤ r) :
    DependsOn (fun z => Tube.weight β o (Cut.edges (internalBonds Ω) r) z /
      Tube.weight β o (internalBonds Ω) z) (region Ω (Cut.boundary r) : Set ↥Ω) := by
  intro z w he
  have hh := ratio β o hr (Finset.Subset.refl (internalBonds Ω)) he
  simpa only [inv_div] using congrArg Inv.inv hh

/-- The two cuts contribute through a single partition ratio. The cost
is the comparison at the outer bond endpoints when the inner bonds
are deleted from the already cut graph. -/
theorem Budget.mass_estimate (h : Budget β C) (o : ↥Ω)
    (hp : 1 ≤ p) (hΩ : box (32*p) ⊆ Ω) :
    (∫ x, mass (induced β o Ω) (layer Ω p) (inside β o p) (outside β o p) x
      ∂XY.product ↥Ω) ≤ C := by
  have hr : 1 ≤ 8*p := by omega
  have hs : 1 ≤ 32*p := by omega
  have hbox := (Angle.box_le_box (by omega : 16*p ≤ 32*p)).trans hΩ
  have hwall : Screens (induced β o Ω) (layer Ω p) (region Ω (box (16*p)))
      (region Ω (Ω \ box (16*p-1))) := screens_cube β o (r := 16*p) (by omega) hbox
  rw [← Tube.weight_internal] at hwall

  rw [inside_eq β o hΩ,outside_eq β o hp hbox,← Tube.weight_internal]
  refine integral_mass_le (good_weight β o _) (good_weight β o _) (good_weight β o _)
    (good_weight β o (Cut.edges (Cut.edges (internalBonds Ω) (32*p)) (8*p))) hwall ?_ ?_
    (Infrared.Wall.double β o hr (by omega) _) (ratio β o hs le_rfl) ?_
  · exact (reverse_ratio β o hr).mono (Finset.coe_subset.mpr (region_mono
      (Finset.sdiff_subset.trans (Angle.box_le_box (by omega)))))
  · refine (reverse_ratio β o hs).mono (Finset.coe_subset.mpr ?_)
    intro x hx
    exact mem_region.mpr (Finset.mem_sdiff.mpr ⟨x.property, fun hw =>
      (Finset.mem_sdiff.mp (mem_region.mp hx)).2 (Angle.box_le_box (by omega) hw)⟩)
  · exact h _ (by omega) Ω o _ (Cut.edges_subset _ _) _
      (fun _ hx => Or.inr (outer_away hp hx))

section
variable (β)

/-- The common angular coordinates at each wall carry a different finite measure. -/
def density (o : ↥Ω) (p i : ℕ) : (↥Ω → Circle) → ℝ :=
  mass (induced β o Ω) (layer Ω (s p i)) (inside β o (s p i)) (outside β o (s p i))

def kernel (o : ↥Ω) (p i : ℕ) : (↥Ω → Circle) → (↥Ω → Circle) → ℝ :=
  link (induced β o Ω) (layer Ω (s p i)) (layer Ω (s p (i+1)))
    (inside β o (s p i)) (outside β o (s p (i+1)))

def entry (o : ↥Ω) (p : ℕ) (F : (↥Ω → Circle) → ℝ) : (↥Ω → Circle) → ℝ :=
  endpoint (induced β o Ω) (layer Ω p) (outside β o p) F

def exit (o : ↥Ω) (p n : ℕ) (G : (↥Ω → Circle) → ℝ) : (↥Ω → Circle) → ℝ :=
  endpoint (induced β o Ω) (layer Ω (s p n)) (inside β o (s p n)) G

theorem good_density (o : ↥Ω) (p i : ℕ) : Good (density β o p i) :=
  good_mass (good_induced β o _) _ (inside_good β o _) (outside_good β o _)

theorem continuous_kernel (o : ↥Ω) (p i : ℕ) : Continuous (Function.uncurry (kernel β o p i)) :=
  link_continuous (good_induced β o _) _ _ (inside_good β o _) (outside_good β o _)

end

theorem Budget.integral_density (h : Budget β C) (o : ↥Ω) (hp : 1 ≤ p)
    (hΩ : box (96*s p n) ⊆ Ω) (hi : i ≤ n) :
    (∫ x, density β o p i x ∂XY.product ↥Ω) ≤ C :=
  h.mass_estimate o (s_pos hp i) (fits hΩ hi (by omega))

theorem Budget.kernel_bound (h : Budget β C) (hC : 0 ≤ C) (o : ↥Ω) (hp : 1 ≤ p)
    (hΩ : box (96*s p n) ⊆ Ω) (hi : i < n) (x y : ↥Ω → Circle) :
    |kernel β o p i x y| ≤ C^2 := by
  rw [kernel,s_succ]
  apply h.link_estimate hC o (s_pos hp i) _ x y
  exact fits (i := i+1) hΩ hi (by rw [s_succ]; omega)

variable (β) in
/-- Every relay is an exact finite-volume conditional expectation. -/
theorem chain (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (96*s p n) ⊆ Ω)
    {F G : (↥Ω → Circle) → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (region Ω (box (2*p)) : Set ↥Ω))
    (hG : DependsOn G (region Ω (Ω \ box (96*s p n)) : Set ↥Ω)) :
    Determinant.pair (XY.product ↥Ω) (density β o p) (kernel β o p) (entry β o p F) (exit β o p n G) n =
      Twist.average (induced β o Ω) (fun z => F z * G z) := by
  have hscreen (i : ℕ) (hi : i ≤ n) :
      Screens (induced β o Ω) (layer Ω (s p i))
        (region Ω (box (16*s p i))) (region Ω (Ω \ box (16*s p i-1))) :=
    screens_cube β o (r := 16*s p i) (by have := s_pos hp i; omega) (fits hΩ hi (by omega))
  have hfar (i : ℕ) (hi : i ≤ n) :
      DependsOn G (region Ω (Ω \ box (16*s p i-1)) : Set ↥Ω) := by
    refine hG.mono (Finset.coe_subset.mpr (region_mono ?_))
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    have hle := s_mono p hi
    exact Finset.mem_sdiff.mpr ⟨ha,fun hm => hb (Angle.box_le_box (by omega) hm)⟩
  have hd (i : ℕ) (_ : i < n) : Disjoint (layer Ω (s p i)) (layer Ω (s p (i+1))) := by
    rw [s_succ]
    exact layer_disjoint Ω (s_pos hp i)

  have he : entry β o p F = endpoint (induced β o Ω) (layer Ω (s p 0))
      (outside β o (s p 0)) F := by rw [s_zero]; rfl
  rw [he]
  refine pair_eq (good_induced β o Ω) n (fun i => layer Ω (s p i))
    (fun i => inside β o (s p i)) (fun i => outside β o (s p i))
    (fun _ => inside_good β _ _) (fun _ => outside_good β _ _) hf hg hd ?_ ?_
  · refine ⟨_,_,@hscreen 0 (Nat.zero_le _),?_,hfar 0 (Nat.zero_le _)⟩
    exact hF.mono (Finset.coe_subset.mpr (region_mono
      (Angle.box_le_box (by rw [s_zero]; omega))))
  · intro i hi
    refine ⟨_,_,@hscreen (i+1) hi,?_,hfar (i+1) hi⟩
    exact region_mono (layer_subset (by rw [s_succ]; omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
