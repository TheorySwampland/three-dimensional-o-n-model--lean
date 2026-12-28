module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Double

/-! # Independent marginals after one or two concentric cuts -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

/-- Cost for cutting all bonds at one radius. Arbitrary earlier
deletions are allowed. -/
def Budget (C : ℝ) : Prop :=
  ∀ r : ℕ, 8 ≤ r → ∀ (Ω : Finset Site) (o : ↥Ω) (D : Finset LatticeBond),
    D ⊆ internalBonds Ω → ∀ A : Finset Site,
      (∀ x ∈ A, 2 * ‖x‖ ≤ r ∨ 2 * (r : ℝ) ≤ ‖x‖) → ∀ a,
        marginal (region Ω A) (Tube.weight betaChi o D) a ≤
          C * marginal (region Ω A) (Tube.weight betaChi o (Cut.edges D r)) a

private theorem two_of_marginal {W U V : (↥Ω → Circle) → ℝ} (hd : Disjoint S T)
    (hm : ∀ z, marginal (region Ω (S∪T)) W z ≤ C * (marginal (region Ω S) U z *
      marginal (region Ω T) V z)) (x y : ↥Ω → Circle) :
    two W (region Ω S) (region Ω T) x y ≤
      C * marginal (region Ω S) U x * marginal (region Ω T) V y := by
  have h₁ : marginal (region Ω S) U (fixAngles (region Ω S) x y) = marginal (region Ω S) U x :=
    marginal_local _ _ (fun _ h => ite_eq_left h)
  have h₂ : marginal (region Ω T) V (fixAngles (region Ω S) x y) = marginal (region Ω T) V y :=
    marginal_local _ _ (fun _ h => ite_eq_right (Finset.disjoint_left.mp (region_disjoint hd.symm) h))
  rw [two,← region_union, mul_assoc]
  exact (hm _).trans_eq (by rw [h₁,h₂])

theorem Budget.single (h : Budget C) (o : ↥Ω) (hr : 8 ≤ r) (hΩ : box r ⊆ Ω)
    (hs : S ⊆ box r) (ht : T ⊆ Ω \ box r)
    (hs' : ∀ x ∈ S, 2*‖x‖ ≤ r) (ht' : ∀ x ∈ T, 2*(r:ℝ) ≤ ‖x‖)
    (x y : ↥Ω → Circle) :
    two (induced betaChi o Ω) (region Ω S) (region Ω T) x y ≤
      C * marginal (region Ω S) (induced betaChi o (box r)) x *
        marginal (region Ω T) (induced betaChi o (Ω \ box r)) y := by
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp (ht b)).2 (hs a)
  refine two_of_marginal hd (fun z => ?_) x y
  rw [← Tube.weight_internal betaChi o Ω,← marginal_cut o hΩ hs ht]
  exact h r hr Ω o _ le_rfl _ (fun u hu => (Finset.mem_union.mp hu).imp (hs' u) (ht' u)) z

theorem Budget.double (h : Budget C) (hC : 0 ≤ C) (o : ↥Ω) {t : ℕ}
    (hr : 8 ≤ r) (hΩ : box t ⊆ Ω) (hrt : r + 2 ≤ t)
    (hs : S ⊆ box r) (ht : T ⊆ Ω \ box t)
    (hs' : ∀ x ∈ S, 2*‖x‖ ≤ r) (ht' : ∀ x ∈ T, 2*(t:ℝ) ≤ ‖x‖)
    (x y : ↥Ω → Circle) :
    two (induced betaChi o Ω) (region Ω S) (region Ω T) x y ≤
      C^2 * marginal (region Ω S) (induced betaChi o (box r)) x *
        marginal (region Ω T) (induced betaChi o (Ω \ box t)) y := by
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp (ht b)).2 (Angle.box_le_box (by omega : r ≤ t) (hs a))
  refine two_of_marginal hd (fun z => ?_) x y
  rw [← Tube.weight_internal betaChi o Ω,← marginal_double o (by omega) hΩ hrt hs ht,
    pow_two,mul_assoc]
  have he : (r:ℝ) ≤ t := Nat.cast_le.mpr (by omega)
  refine (h t (by omega) Ω o _ le_rfl _ ?_ z).trans
    (mul_le_mul_of_nonneg_left (h r hr Ω o _ (Cut.edges_subset _ _) _ ?_ z) hC)
  · intro u hu
    exact (Finset.mem_union.mp hu).imp (fun ha => (hs' u ha).trans he) (ht' u)
  · intro u hu
    exact (Finset.mem_union.mp hu).imp (hs' u)
      (fun hb => (mul_le_mul_of_nonneg_left he zero_le_two).trans (ht' u hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
