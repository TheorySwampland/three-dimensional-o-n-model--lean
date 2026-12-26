module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Probe

/-! Splitting a common translation over two distinct ordinary moments. The product of the two interpolation polynomials vanishes after summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Zero α] {s t : Finset ι} {i j : ι}
  {U : ι → Finset α} {q : ι → α → ℝ} {z : ι → α} {F G : (ι → α) → ℝ}

variable {R : Rule ι α} {J : Finset ι} {b : ℝ}

variable [DecidableEq α] {P : α → α → ℝ} {K : (ι → α) → ℝ}

def remainder (P : α → α → ℝ) (x y : α) := (if x = y then 1 else 0) - P x y

def residual (R : Rule ι α) (i : ι) (P : α → α → ℝ) (F : (ι → α) → ℝ) (x : α) :=
  contract R.nodes i (remainder P x) F

omit [Fintype ι] [Zero α] in
theorem residual_eq (R : Rule ι α) (P : α → α → ℝ) (F : (ι → α) → ℝ)
    {x : α} (hx : x ∈ R.nodes i) (z : ι → α) :
    residual R i P F x z = set i x F z - contract R.nodes i (P x) F z := by
  simp only [residual, contract, remainder, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, ite_eq_left hx]

omit [Fintype ι] [DecidableEq ι] [Zero α] in
theorem Split.quadratic (h : Split R i P) (f g : α → ℝ) :
    ∑ x ∈ R.nodes i, R.weight i x * ((∑ a ∈ R.nodes i, P x a * f a) *
      ∑ b ∈ R.nodes i, P x b * g b) = 0 := by
  have h₁ (x : α) : R.weight i x * ((∑ a ∈ R.nodes i, P x a * f a) *
      ∑ b ∈ R.nodes i, P x b * g b) =
      ∑ a ∈ R.nodes i, ∑ b ∈ R.nodes i, R.weight i x * P x a * P x b * (f a * g b) := by
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl fun x _ => h₁ x, sum_comm]
  refine sum_eq_zero fun a ha => ?_
  rw [sum_comm]
  exact sum_eq_zero fun b hb => by rw [← sum_mul, h.vanish a ha b hb, zero_mul]

omit [Fintype ι] [Zero α] in
theorem Split.decompose (h : Split R i P) (F G : (ι → α) → ℝ) (z : ι → α) (k : ℝ) :
    ∑ x ∈ R.nodes i, R.weight i x * (set i x F z * set i x G z * k) =
      ∑ x ∈ R.nodes i, R.weight i x *
        (residual R i P F x z * set i x G z * k +
          ∑ y ∈ R.nodes i, P x y * (set i y F z * residual R i P G x z * k)) := by
  have hv : ∑ x ∈ R.nodes i, R.weight i x *
      (contract R.nodes i (P x) F z * contract R.nodes i (P x) G z) = 0 :=
    h.quadratic (fun y => set i y F z) (fun y => set i y G z)
  rw [← sub_zero (∑ x ∈ R.nodes i, _), ← zero_mul k, ← hv, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [residual_eq R P F hx, residual_eq R P G hx]
  have he (v : ℝ) : ∑ y ∈ R.nodes i, P x y * (set i y F z * v * k) =
      contract R.nodes i (P x) F z * v * k := by
    rw [contract, sum_mul, sum_mul]
    exact sum_congr rfl fun y _ => by ring
  rw [he]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end
