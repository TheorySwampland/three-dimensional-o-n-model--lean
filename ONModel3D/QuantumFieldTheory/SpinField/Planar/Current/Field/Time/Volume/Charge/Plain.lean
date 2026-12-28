module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Fare

/-! When no shorter auxiliary step is available, keep only the
ordinary entrance leg in the separated estimate. Positive and zero
fractional weights are treated in the same sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain Paired)
open Relative.Probe (frame)
open Threshold (axial)
open Qualification (amplitude)
open scoped Classical


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {m B ℓ v : ℕ}
    {D : Finset Site} {p : S.I → ℝ} {d : Site → ℝ} {C n : ℝ}

def terminalFee (ν : ProbabilityMeasure (SpinConfiguration 2)) (m ℓ : ℕ) (C n : ℝ) :=
  C * (72 * amplitude ν (ℓ/4))^(m+1) * axial ν ℓ * (((m:ℝ)+2) * n^(m+1))

theorem terminalFee_nonneg (hν : IsFreeBoundaryState betaChi ν) (m ℓ : ℕ)
    (hC : 0 ≤ C) (hn : 0 ≤ n) : 0 ≤ terminalFee ν m ℓ C n := by
  have := Qualification.amplitude_pos hν (ℓ/4)
  have := Threshold.axial_nonneg hν ℓ
  unfold terminalFee
  positivity

theorem plain_spaced (hi : Indexed S) (hf : frame S.o v ⊆ domain S)
    (hD : D ⊆ frame S.o v) (hν : IsFreeBoundaryState betaChi ν)
    (hp₀ : 0 ≤ p) (hp : p ≤ S.q)
    (hd : ∀ x ∈ D, 0 ≤ d x ∧ d x ≤ 1) (hn : ∑ x ∈ D, d x ≤ n)
    (hC : 0 < C) (a b : S.I)
    (ht : Paired ν (m+2) B C S (S.panel v : Set S.I) b ℓ 1) :
    spaced S.graph a b D S.P p d (S.loc b) (m+2) B ℓ ≤
      terminalFee ν m ℓ C n * ∑ x ∈ D, Bridge.response S.graph p a (S.P x) := by
  let F (x : ↥D) := Bridge.response S.graph p a (S.P x.val)
  let E := C * (72 * amplitude ν (ℓ/4))^(m+1) * axial ν ℓ
  let w : ↥D → ℝ := d ∘ Subtype.val
  have hw : 0 ≤ w := fun x => (hd _ x.property).1
  have hF : 0 ≤ F := fun _ => Bridge.response_nonneg ..
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hC.le
    (pow_nonneg (mul_nonneg (by norm_num) (Qualification.amplitude_pos hν _).le) _))
    (Threshold.axial_nonneg hν _)
  have h₀ := Finset.sum_nonneg (s := Finset.univ) fun x _ => hw x
  have h₁ : ∑ x, w x ≤ n := by
    change ∑ x : ↥D, d x.val ≤ n
    rwa [← Finset.sum_subtype D (fun _ => Iff.rfl) d]
  have h₂ : ∑ x, w x * F x ≤ ∑ x ∈ D, Bridge.response S.graph p a (S.P x) := by
    rw [Finset.sum_subtype D (fun _ => Iff.rfl) (fun x => Bridge.response S.graph p a (S.P x))]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hF _) (hd _ x.property).2
  calc
    _ ≤ E * ∑ t : Fin (m+2) → ↥D, product w t * ∑ i, F (t i) := by
      rw [Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (spread (m+2) (Subtype.val : ↥D → Site) (S.loc b) B ℓ))
        (fun t _ _ => mul_nonneg hE (mul_nonneg (product_nonneg hw t)
          (Finset.sum_nonneg fun i _ => hF (t i)))))
      refine Finset.sum_le_sum fun t ht' => ?_
      let L := List.ofFn fun i => S.P (t i).val
      have hloc : L.map S.loc = List.ofFn fun i => (t i).val := by
        unfold L
        rw [List.map_ofFn]
        exact congrArg List.ofFn (funext fun i => hi.right (hf (hD (t i).property)))
      have hu := ht (w := L) (u := a) hp₀ hp List.length_ofFn (fun x hx => by
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact Arrival.mem_panel.mpr (by
          rw [hi.right (hf (hD (t i).property))]
          exact hD (t i).property)) (by rw [hloc]; exact (Finset.mem_filter.mp ht').2)
      unfold marks
      rw [integral_const_mul, mul_left_comm E]
      refine mul_le_mul_of_nonneg_left ?_ (product_nonneg hw t)
      rw [one_mul, List.map_ofFn (f := fun i => S.P (t i).val)
        (g := fun x => Bridge.response S.graph p a x), List.sum_ofFn] at hu
      exact hu
    _ ≤ _ := by
      rw [single_sum w F (m+1), terminalFee, mul_assoc _ _ (∑ x ∈ D, _)]
      refine mul_le_mul_of_nonneg_left ?_ hE
      push_cast
      rw [add_assoc,one_add_one_eq_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ _) (by positivity)) h₂
        (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hF x)) (by have := h₀.trans h₁; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
