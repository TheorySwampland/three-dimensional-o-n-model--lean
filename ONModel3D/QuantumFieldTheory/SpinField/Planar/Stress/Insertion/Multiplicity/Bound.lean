module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Representation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Uniform radial bound for an arbitrary energy-three tensor.
The magnetic transfer and the contraction of the moving sphere keep
the constant independent of the length of the spectator word. -/

open Stress.Geometry Stress.Visible.Spin
open WardFlux WardFlux.Single
open Buffer (inserted)
open Compressed (moved shift)
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {u : Point 2}
    {T : Family (Primary G Δ 3)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem pairing_bound_of_tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (T : Family (Primary (magneticExtension K) Δ 3)) (a b : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ∀ u ∈ transition, ∀ {ι : Type} [Fintype ι]
      (w : ι → Word) (c : ι → ℝ),
      |∑ j, c j * pairingValue (active (magneticExtension K) Δ (values T)) Δ i a b u (w j)| ≤
        C * ‖combine w c (vector (magneticExtension K) Δ)‖ := by
  let H := magneticExtension K
  have hc := magneticExtension_conformal hν hS h
  have hH : ∀ m (l : Fin m → Fin 2) (v : Config 2 m), Function.Injective v →
      H m (.inl ∘ l) v = K m l v := fun m l v _ => congrFun (magneticExtension_spin _ _ _) v
  have hb := boundedOrbit hν hS h hH hc
  obtain ⟨C,hC,hP⟩ := buffered_operator hν hS h hH hc
  let A := (32:ℝ)^(Δ+3)
  have hA : 0 < A := by unfold A; positivity
  let v := (T a b).val
  refine ⟨A * ‖v‖ * C + 1,by positivity,?_⟩
  intro i u hu ι _ w c
  obtain ⟨h₁,h₂⟩ := marked_shell hu
  obtain ⟨P,hp,he⟩ := hP _ h₁ h₂ i
  let d := A * radius (marked u)^(2*Δ)
  have hΔ := one_half_pos.trans h.lower
  have hr : 0 < radius (marked u) := lt_of_lt_of_le (by norm_num) h₁
  have hd : 0 < d := mul_pos hA (Real.rpow_pos_of_pos hr _)
  have hd' : d ≤ A := mul_le_of_le_one_right hA.le
    (Real.rpow_le_one hr.le (h₂.trans (by norm_num)) (by positivity))
  have hf : (∑ j, c j * pairingValue (active H Δ (values T)) Δ i a b u (w j)) =
      d * ⟪v,P (combine w c (moved H Δ u))⟫_ℝ := by
    rw [combine,map_sum,inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [marked_packet hc hb T hu i P he,map_smul,real_inner_smul_right]
    exact mul_left_comm _ _ _
  rw [hf,abs_mul,abs_of_pos hd]
  let f := combine w c (moved H Δ u)
  refine (mul_le_mul hd' (abs_real_inner_le_norm v (P f)) (abs_nonneg _) hA.le).trans ?_
  rw [← mul_assoc]
  have hm := (P.le_opNorm f).trans (mul_le_mul hp
    (Compressed.moved_bound hc hb (transition_width hu).2 w c) (norm_nonneg _) hC.le)
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A * ‖v‖)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem representation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (T : Family (Primary (magneticExtension K) Δ 3)) :
    Nonempty (Representation (magneticExtension K)
      (active (magneticExtension K) Δ (values T)) Δ) := by
  classical
  let H := magneticExtension K
  let G := active H Δ (values T)
  choose C hC hb using pairing_bound_of_tensor hν hS h T
  have hv (i : Fin 2) (a b : Fin 3) (z : Point 2) :
      ∃ v : Space H Δ, ‖v‖ ≤ C a b ∧ (z ∈ transition → ∀ w : Word,
        ⟪v, vector H Δ w⟫_ℝ = pairingValue G Δ i a b z w) := by
    by_cases hz : z ∈ transition
    · have he (p : Raw) :
          ‖lin (pairingValue G Δ i a b z) p‖ ≤ C a b * ‖lift H Δ p‖ := by
        rw [← lin_vector, lin_combine, lin_combine]
        simpa only [combine, smul_eq_mul, Real.norm_eq_abs] using
          hb a b i z hz (fun j : p.support => j.val) (fun j => p j.val)
      obtain ⟨v,hv,hr⟩ := riesz_word (hC a b).le he
      exact ⟨v,hv,fun _ => hr⟩
    exact ⟨0,by rw [norm_zero]; exact (hC a b).le, fun h => (hz h).elim⟩
  choose J hJ hr using hv
  refine ⟨⟨J, fun i a b => ⟨C a b, hC a b, hJ i a b⟩, ?_⟩⟩
  intro m i l y hy a b z hz
  rw [state, dite_eq_left hy]
  exact hr i a b z hz (hy.word l)

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
