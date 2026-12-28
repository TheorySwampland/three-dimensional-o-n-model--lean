module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Budget
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Cube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Budget

/-! One and two cuts on the same heated graph. The comparison applies
after arbitrary prior deletions, and the middle component is integrated out. -/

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
theorem screens_cube (o : ↥Ω) (hr : 1 ≤ r) (hΩ : box r ⊆ Ω) :
    Screens (induced β o Ω) (region Ω (cubeWall r))
      (region Ω (box r)) (region Ω (Ω \ box (r-1))) := by
  have h := XY.Current.internal_mono hΩ
  rw [← Tube.weight_internal]
  intro F G hf hg hF hG x
  refine screens_of_factor (S := region Ω (cubeWall r)) (good_weight β o (internalBonds (box r)))
    (good_weight β o (internalBonds Ω \ internalBonds (box r))) ?_ ?_
    (fun z => (separate β o h z).symm) ?_ hf hg hF hG x
  · exact fun z w e => local_weight β o h (fun _ he => mem_internal.mp he) e
  · exact fun z w e => local_weight β o Finset.sdiff_subset (outside_support hr) e
  · intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hx
    exact mem_region.mpr (Finset.mem_sdiff.mpr
      ⟨mem_region.mp hx,(Finset.mem_sdiff.mp (mem_region.mp hy)).2⟩)

variable (β) in
theorem marginal_cut (o : ↥Ω) {r : ℕ} {S T : Finset Site}
    (hr : box r ⊆ Ω) (hS : S ⊆ box r) (hT : T ⊆ Ω \ box r) (x : ↥Ω → Circle) :
    marginal (region Ω (S ∪ T))
      (Tube.weight β o (Cut.edges (internalBonds Ω) r)) x =
    marginal (region Ω S) (induced β o (box r)) x *
      marginal (region Ω T) (induced β o (Ω \ box r)) x := by
  have hd : Disjoint (box r) (Ω \ box r) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  rw [one_cut β o hr, region_union]
  exact marginal_mul (I := ↥Ω) (continuous_graphWeight _ _ _) (continuous_graphWeight _ _ _)
    (graphWeight_pos _ _ _) (graphWeight_pos _ _ _) (region_disjoint hd)
    (region_mono hS) (region_mono hT) (fun _ _ h => induced_depends β o hr _ _ h)
    (fun _ _ h => induced_depends β o Finset.sdiff_subset _ _ h) x

section
variable (β)

private theorem marginal_independent (o : ↥Ω) {A B U S T : Finset Site}
    (ha : A ⊆ Ω) (hb : B ⊆ Ω) (hu : U ⊆ Ω) (hd : Disjoint A B)
    (he : Disjoint (A ∪ B) U) (hS : S ⊆ A) (hT : T ⊆ B) (x : ↥Ω → Circle) :
    marginal (region Ω (S ∪ T))
      (fun z => (induced β o A z * induced β o B z) * induced β o U z) x =
      marginal (region Ω S) (induced β o A) x *
        marginal (region Ω T) (induced β o B) x := by
  have hAB : DependsOn (fun z => induced β o A z * induced β o B z)
      (region Ω (A ∪ B) : Set ↥Ω) := by
    intro z w h
    exact congrArg₂ (· * ·)
      (induced_depends _ o ha z w fun i hi => h i (region_mono Finset.subset_union_left hi))
      (induced_depends _ o hb z w fun i hi => h i (region_mono Finset.subset_union_right hi))
  have hc : Continuous (fun z => induced β o A z * induced β o B z) :=
    (continuous_graphWeight _ _ _).fun_mul (continuous_graphWeight _ _ _)
  have hp (z) : 0 < induced β o A z * induced β o B z :=
    mul_pos (graphWeight_pos _ _ _ _) (graphWeight_pos _ _ _ _)
  refine (marginal_single (V := induced β o U) hc (continuous_graphWeight _ _ _) hp (graphWeight_pos _ _ _)
    (region_disjoint he) (region_mono (Finset.union_subset_union hS hT))
    hAB (fun _ _ h => induced_depends β o hu _ _ h) x).trans ?_
  rw [region_union]
  exact marginal_mul (I := ↥Ω) (continuous_graphWeight _ _ _) (continuous_graphWeight _ _ _)
    (graphWeight_pos _ _ _) (graphWeight_pos _ _ _) (region_disjoint hd)
    (region_mono hS) (region_mono hT) (fun _ _ h => induced_depends β o ha _ _ h)
    (fun _ _ h => induced_depends β o hb _ _ h) x

theorem marginal_double (o : ↥Ω) {r s : ℕ} {S T : Finset Site}
    (_hr : 1 ≤ r) (hs : box s ⊆ Ω) (hrs : r + 2 ≤ s)
    (hS : S ⊆ box r) (hT : T ⊆ Ω \ box s) (x : ↥Ω → Circle) :
    marginal (region Ω (S ∪ T))
      (Tube.weight β o (Cut.edges (Cut.edges (internalBonds Ω) s) r)) x =
      marginal (region Ω S) (induced β o (box r)) x *
        marginal (region Ω T) (induced β o (Ω \ box s)) x := by
  have hr := Critical.Cut.box_subset (show r ≤ s by omega)
  rw [two_cut β o hs hr]
  refine marginal_independent β o (hr.trans hs) Finset.sdiff_subset
    (Finset.sdiff_subset.trans hs) ?_ ?_ hS hT x
  · exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (hr hx)
  · refine Finset.disjoint_left.mpr fun _ hx hy => ?_
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp hy).2 h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1

end

theorem Budget.single (h : Budget β C) (o : ↥Ω) (hr : 8 ≤ r) (hΩ : box r ⊆ Ω)
    (hs : S ⊆ box r) (ht : T ⊆ Ω \ box r)
    (hs' : ∀ x ∈ S, 2*‖x‖ ≤ r) (ht' : ∀ x ∈ T, 2*(r:ℝ) ≤ ‖x‖)
    (x y : ↥Ω → Circle) :
    two (induced β o Ω) (region Ω S) (region Ω T) x y ≤
      C * marginal (region Ω S) (induced β o (box r)) x *
        marginal (region Ω T) (induced β o (Ω \ box r)) y := by
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp (ht b)).2 (hs a)
  refine two_of_marginal hd (fun z => ?_) x y
  rw [← Tube.weight_internal β o Ω,← marginal_cut β o hΩ hs ht]
  exact h r hr Ω o _ le_rfl _ (fun u hu => (Finset.mem_union.mp hu).imp (hs' u) (ht' u)) z

theorem Budget.double (h : Budget β C) (hC : 0 ≤ C) (o : ↥Ω) {t : ℕ}
    (hr : 8 ≤ r) (hΩ : box t ⊆ Ω) (hrt : r + 2 ≤ t)
    (hs : S ⊆ box r) (ht : T ⊆ Ω \ box t)
    (hs' : ∀ x ∈ S, 2*‖x‖ ≤ r) (ht' : ∀ x ∈ T, 2*(t:ℝ) ≤ ‖x‖)
    (x y : ↥Ω → Circle) :
    two (induced β o Ω) (region Ω S) (region Ω T) x y ≤
      C^2 * marginal (region Ω S) (induced β o (box r)) x *
        marginal (region Ω T) (induced β o (Ω \ box t)) y := by
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp (ht b)).2 (Angle.box_le_box (by omega : r ≤ t) (hs a))
  refine two_of_marginal hd (fun z => ?_) x y
  rw [← Tube.weight_internal β o Ω,← marginal_double β o (by omega) hΩ hrt hs ht,
    pow_two,mul_assoc]
  have he : (r:ℝ) ≤ t := Nat.cast_le.mpr (by omega)
  refine (h t (by omega) Ω o _ le_rfl _ ?_ z).trans
    (mul_le_mul_of_nonneg_left (h r hr Ω o _ (Cut.edges_subset _ _) _ ?_ z) hC)
  · intro u hu
    exact (Finset.mem_union.mp hu).imp (fun ha => (hs' u ha).trans he) (ht' u)
  · intro u hu
    exact (Finset.mem_union.mp hu).imp (hs' u)
      (fun hb => (mul_le_mul_of_nonneg_left he zero_le_two).trans (ht' u hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
