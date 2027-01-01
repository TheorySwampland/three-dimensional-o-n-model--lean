module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Insert

/-! Apply the one-cube estimate sequentially. The still-active
factors and the cuts already made remain exterior at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

def shifted (x : I → Site) (F : I → Observable) (i : I) (σ : SpinConfiguration 2) :=
  F i (StatisticalMechanics.shift (x i) σ)

theorem iterate (h : Clear s x) (hf : ∀ i, Local (s i) (F i))
    (hC : 0 < C) (he : Estimate ν C) (t : Finset I)
    (hh : ∀ i ∈ t, Far (s i) (x i) H) (hp : ∀ σ, 0 ≤ H σ) :
    (∫ σ, (∏ i ∈ t, shifted x F i σ) * H σ ∂ν.toMeasure) ≤
      (∏ i ∈ t, C * avg (s i) (F i)) *
        ∫ σ, (∏ i ∈ t, cut ν s x i σ) * H σ ∂ν.toMeasure := by
  induction t using Finset.induction_on generalizing H with
  | empty => simp
  | insert i t hi ih =>
    let H' := fun σ => cut ν s x i σ * H σ
    have hi' (j) (hj : j ∈ t) : i ≠ j := fun he => hi (he.symm ▸ hj)
    have hm (j) : Near (s j) (x j) (shifted x F j) :=
      near_shift _ (hf j).1 (hf j).2.1
    have h₁ := he (s i) (h.pos i) (x i) (F i) _ (hf i)
      ((Far.prod (f := shifted x F) (t := t)
        (fun j hj => h.far (hi' j hj) (hm j))).mul (hh i (mem_insert_self ..)))
      (fun σ => mul_nonneg (prod_nonneg (fun j _ => (hf j).2.2 _)) (hp σ))
    have h₂ := ih (H := H') (fun j hj =>
      (h.far (hi' j hj).symm (h.near ν i)).mul (hh j (mem_insert_of_mem hj)))
      (fun σ => mul_nonneg (factor_pos ..).le (hp σ))
    simp only [prod_insert hi,mul_assoc]
    rw [← mul_assoc C (avg (s i) (F i))]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le
      (integral_nonneg (hf i).2.2)))
    unfold H' at h₂
    simp_rw [mul_left_comm _ (cut ν s x i _)] at h₂
    exact h₂

theorem product (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {I : Type} {s : I → ℕ} {x : I → Site} {F : I → Observable},
      Clear s x → (∀ i, Local (s i) (F i)) → ∀ t : Finset I,
      (∫ σ, ∏ i ∈ t, shifted x F i σ ∂ν.toMeasure) ≤
        C^t.card * ∏ i ∈ t, avg (s i) (F i) := by
  obtain ⟨P,hP,h₁⟩ := insert hν ht
  obtain ⟨Q,hQ,h₂⟩ := deletion hν ht
  refine ⟨P*Q,mul_pos hP hQ,?_⟩
  intro I s x F h hf t
  have h₃ := iterate h hf hP h₁ t (H := fun _ => 1)
    (fun _ _ => ⟨continuous_const,∅,fun _ _ _ => rfl,by simp⟩) (fun _ => zero_le_one)
  simp only [mul_one,prod_mul_distrib,prod_const] at h₃
  rw [mul_pow,mul_right_comm]
  exact h₃.trans (mul_le_mul_of_nonneg_left (h₂ h t)
    (mul_nonneg (pow_pos hP _).le (prod_nonneg fun i _ => integral_nonneg (hf i).2.2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
