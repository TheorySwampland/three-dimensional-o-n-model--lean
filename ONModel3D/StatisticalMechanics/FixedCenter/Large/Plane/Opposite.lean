module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Coordinate
import Mathlib.Tactic.Ring

/-! At fixed squares of the first coordinate the two coordinates carry
independent signs. The mean of the first increases in the amplitudes and
the transverse two-point function decreases, so their covariance is not
positive, uniform-phase-diagram/arm/rotation.md, (4), first item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (Graph Density splitTwo twoCoord left right
  spin edge average Positive Word continuous_right continuous_spin right_sample spin_sample
  radius_pair_mem monotone_word)
open QuantumFieldTheory.SpinField.Critical.AxialComparison (otherBlock antitone_otherBlock)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {A : E → ℝ} {g : I → ℝ}

/-- The two-component system with equal couplings and a field along the first axis. -/
def graph (u v : E → I) (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) : Graph I E where
  x := u
  y := v
  J := A
  K := A
  h := g
  g := 0
  hJ := hA
  hK := hA
  hh := hg
  hg := le_rfl

theorem boltzmann_graph (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (η : I → Spin 2) :
    (graph u v hA hg).boltzmann (splitTwo.coord ∘ η) = Real.exp (rotorAction u v A g η) := by
  have hi (s t : Spin 2) : ⟪s.val,t.val⟫_ℝ = s.val 0 * t.val 0 + s.val 1 * t.val 1 := by
    rw [PiLp.inner_apply]
    change ∑ k : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  simp only [Graph.boltzmann, graph, rotorAction, exchange, projection, left, right, spin,
    Function.comp_apply, Pi.zero_apply, zero_mul, add_zero, hi, splitTwo, twoCoord,
    QuantumFieldTheory.SpinField.OrderedPhase.Radial.pair, mul_zero, mul_add]

theorem density_graph (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) :
    Density splitTwo (graph u v hA hg) (prior I 2)
      (fun η => Real.exp (rotorAction u v A g η)) 1 := by
  refine ⟨one_pos, fun H _ => ?_⟩
  simp only [boltzmann_graph, one_mul, mul_comm (H _)]

/-- The amplitude of the second coordinate at two sites times the conditional mean of the signs. -/
def transverse (u v : E → I) (A : E → ℝ) (k j : I) (w : I → unitInterval) : ℝ :=
  (QuantumFieldTheory.SpinField.Critical.AxialComparison.radius w k *
    QuantumFieldTheory.SpinField.Critical.AxialComparison.radius w j) *
      average splitTwo.Q.μ splitTwo.Q.dir u v A 0 (edge splitTwo.Q.dir k j) w

theorem transverse_nonneg (hA : ∀ e, 0 ≤ A e) (k j : I) (w : I → unitInterval) :
    0 ≤ transverse u v A k j w :=
  mul_nonneg (radius_pair_mem k j w).1 ((splitTwo.Q.good u v hA le_rfl).mem (.edge k j) w).1

theorem transverse_mono (hA : ∀ e, 0 ≤ A e) (k j : I) : Monotone (transverse u v A k j) :=
  monotone_word k j ((splitTwo.Q.good u v hA le_rfl).mono (.edge k j))
    ((splitTwo.Q.good u v hA le_rfl).mem (.edge k j))

theorem conditional_right (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (c : ℝ) (k j : I)
    (w : I → unitInterval) :
    (graph u v hA hg).conditional splitTwo.P splitTwo.Q (fun z => c * right k j z) w =
      c * transverse u v A k j (otherBlock w) := by
  have h := (graph u v hA hg).conditional_right splitTwo.P splitTwo.Q w (r := 0)
    (H := fun z => c * right k j z) (.edge k j) (fun a b => by
      rw [right_sample, zero_add, ← mul_assoc])
  rw [h, zero_add]
  exact mul_assoc _ _ _

theorem conditional_mul (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (c : ℝ) (i k j : I)
    (w : I → unitInterval) :
    (graph u v hA hg).conditional splitTwo.P splitTwo.Q (fun z => c * right k j z) w *
        (graph u v hA hg).conditional splitTwo.P splitTwo.Q (spin i) w =
      (graph u v hA hg).conditional splitTwo.P splitTwo.Q
        ((fun z => c * right k j z) * spin i) w :=
  (graph u v hA hg).conditional_right_mul splitTwo.P splitTwo.Q w (r := 0)
    (H := fun z => c * right k j z) (.edge k j) (fun a b => by
      rw [right_sample, zero_add, ← mul_assoc]) i

theorem conditional_spin_nonneg (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (i : I)
    (w : I → unitInterval) :
    0 ≤ (graph u v hA hg).conditional splitTwo.P splitTwo.Q (spin i) w := by
  rw [(graph u v hA hg).conditional_spin]
  exact mul_nonneg (QuantumFieldTheory.SpinField.Critical.AxialComparison.radius_nonneg _ _)
    ((splitTwo.P.good u v hA hg).mem (.face i) w).1

omit [Fintype I] in
private theorem right_value (k j : I) (η : I → Spin 2) :
    right k j (splitTwo.coord ∘ η) = (η k).val 1 * (η j).val 1 := by
  simp [right, splitTwo, twoCoord, QuantumFieldTheory.SpinField.OrderedPhase.Radial.pair]

omit [Fintype I] in
private theorem spin_value (i : I) (η : I → Spin 2) :
    spin i (splitTwo.coord ∘ η) = (η i).val 0 := rfl

/-- The covariance of the longitudinal mean and the transverse pair is nonpositive. -/
theorem mean_opposite (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (i k j : I) :
    mean (rotorAction u v A g) (fun η => (η i).val 0 * ((η k).val 1 * (η j).val 1)) ≤
      mean (rotorAction u v A g) (fun η => (η i).val 0) *
        mean (rotorAction u v A g) (fun η => (η k).val 1 * (η j).val 1) := by
  have hd := density_graph (u := u) (v := v) hA hg
  have hp := hd.positive (F := fun z => -1 * right k j z) (G := spin i)
    ((continuous_right k j).const_mul _) (continuous_spin i) (by
      intro w w' hw
      rw [conditional_right, conditional_right]
      simpa using transverse_mono hA k j (antitone_otherBlock hw))
    ((graph u v hA hg).monotone_spin _ _ i) fun w => (conditional_mul hA hg _ i k j w).le
  simp only [Positive, right_value, spin_value] at hp
  have hz : 0 < partition (rotorAction u v A g) :=
    LeeYang.partition_pos (continuous_rotorAction u v A g)
  have h1 : (∫ η, Real.exp (rotorAction u v A g η) ∂prior I 2) = partition (rotorAction u v A g) :=
    rfl
  have h2 : (∫ η, Real.exp (rotorAction u v A g η) * (-1 * ((η k).val 1 * (η j).val 1)) ∂prior I 2) =
      -∫ η, (η k).val 1 * (η j).val 1 * Real.exp (rotorAction u v A g η) ∂prior I 2 := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun η => by ring)
  have h3 : (∫ η, Real.exp (rotorAction u v A g η) *
      (-1 * ((η k).val 1 * (η j).val 1) * (η i).val 0) ∂prior I 2) =
      -∫ η, (η i).val 0 * ((η k).val 1 * (η j).val 1) *
        Real.exp (rotorAction u v A g η) ∂prior I 2 := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun η => by ring)
  have h4 : (∫ η, Real.exp (rotorAction u v A g η) * (η i).val 0 ∂prior I 2) =
      ∫ η, (η i).val 0 * Real.exp (rotorAction u v A g η) ∂prior I 2 :=
    integral_congr_ae (ae_of_all _ fun η => mul_comm _ _)
  rw [h1, h2, h3, h4] at hp
  simp only [mean]
  rw [div_mul_div_comm, div_le_div_iff₀ hz (mul_pos hz hz)]
  nlinarith only [hp, hz, mul_le_mul_of_nonneg_right hp hz.le]

theorem mean_pair_nonneg (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (k j : I) :
    0 ≤ mean (rotorAction u v A g) (fun η => (η k).val 1 * (η j).val 1) := by
  have hd := density_graph (u := u) (v := v) hA hg
  refine div_nonneg ?_ (LeeYang.partition_pos (continuous_rotorAction u v A g)).le
  have h := hd.integral_conditional (H := fun z => 1 * right k j z)
    ((continuous_right k j).const_mul _)
  simp only [right_value, one_mul] at h
  simp only [mul_comm (_ * _) (Real.exp _)]
  rw [h]
  refine integral_nonneg fun w => mul_nonneg ?_ (((graph u v hA hg).mass_partition _ _).pos w).le
  have hc := conditional_right (u := u) (v := v) hA hg 1 k j w
  simp only [one_mul] at hc
  rw [hc]
  exact transverse_nonneg hA k j _

theorem mean_triple_nonneg (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (i k j : I) :
    0 ≤ mean (rotorAction u v A g) (fun η => (η i).val 0 * ((η k).val 1 * (η j).val 1)) := by
  have hd := density_graph (u := u) (v := v) hA hg
  refine div_nonneg ?_ (LeeYang.partition_pos (continuous_rotorAction u v A g)).le
  have h := hd.integral_conditional (H := (fun z => 1 * right k j z) * spin i)
    (((continuous_right k j).const_mul _).mul (continuous_spin i))
  simp only [Pi.mul_apply, right_value, spin_value, one_mul] at h
  have he (η : I → Spin 2) : (η i).val 0 * ((η k).val 1 * (η j).val 1) *
      Real.exp (rotorAction u v A g η) = Real.exp (rotorAction u v A g η) *
        ((η k).val 1 * (η j).val 1 * (η i).val 0) := by ring
  simp only [he]
  rw [h]
  refine integral_nonneg fun w => mul_nonneg ?_ (((graph u v hA hg).mass_partition _ _).pos w).le
  have hc := conditional_mul (u := u) (v := v) hA hg 1 i k j w
  rw [conditional_right] at hc
  simp only [one_mul] at hc
  refine le_of_le_of_eq ?_ hc
  exact mul_nonneg (transverse_nonneg hA k j _) (conditional_spin_nonneg hA hg i w)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
