module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Result

/-! Separate the sum over the marks spent on the paths from the readings that remain in the graph. The latter are independent of the former positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

theorem detach (W : J → I → ℝ) (hu : U ⊆ S) (t : I → ℝ) (F : (J → I) → ℝ)
    (hi : ∀ Y Y' : J → I, (∀ j ∈ S \ U, Y j = Y' j) → F Y = F Y') :
    average W S (fun Y => (∏ j ∈ U, t (Y j)) * F Y) =
      (∏ j ∈ U, ∑ i, W j i * t i) * average W (S \ U) F := by
  let H (Y : J → I) := (∏ j ∈ Finset.univ \ U, weight W (S \ U) j (Y j)) * F Y
  have hh (Y Y' : J → I) (he : ∀ j, j ∉ U → Y j = Y' j) : H Y = H Y' := by
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => by
      rw [he j (Finset.mem_sdiff.mp hj).2]) (hi _ _ fun j hj => he j (Finset.mem_sdiff.mp hj).2)
  have he (T : Finset J) (Y : J → I) (ht : ∀ j, j ∉ U → (j ∈ T ↔ j ∈ S \ U)) :
      (∏ j, weight W T j (Y j)) * F Y =
        (∏ j ∈ U, weight W T j (Y j)) * H Y := by
    unfold H
    rw [← mul_assoc,← Finset.prod_mul_prod_compl U
      (fun j => weight W T j (Y j))]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by
      simp only [weight,ht j (Finset.mem_sdiff.mp hj).2]
  let x := Classical.choice (inferInstance : Nonempty I)
  have hl : average W S (fun Y => (∏ j ∈ U, t (Y j)) * F Y) =
      ∑ Y : J → I, (∏ j ∈ U, W j (Y j) * t (Y j)) * H Y := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [mul_left_comm,he S Y (by intro j hj; simp [hj]),← mul_assoc,Finset.prod_mul_distrib]
    rw [mul_comm (∏ j ∈ U, t (Y j))]
    exact congrArg (· * H Y) (congrArg (· * ∏ j ∈ U, t (Y j))
      (Finset.prod_congr rfl fun j hj => ite_eq_left (hu hj)))
  have hr : average W (S \ U) F =
      ∑ Y : J → I, (∏ _j ∈ U, (Fintype.card I:ℝ)⁻¹) * H Y := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [he _ Y (fun _ _ => Iff.rfl)]
    exact congrArg (· * H Y) (Finset.prod_congr rfl fun j hj => ite_eq_right
      (fun h => (Finset.mem_sdiff.mp h).2 hj))
  rw [hl,hr,factor U (fun j i => W j i * t i) H hh x,
    factor U (fun _ _ => (Fintype.card I:ℝ)⁻¹) H hh x]
  simp [Fintype.card_ne_zero]

variable [DecidableEq I] {E : Type} [Fintype E]

omit [Nonempty I] [Fintype J] in
theorem harmonic_congr (g : Graph I E) (q : I → ℝ) {Y Y' : J → I}
    (he : ∀ j ∈ S, Y j = Y' j) :
    Probe.harmonic g Y S q = Probe.harmonic g Y' S q := by
  have hd {T : Finset J} (h : T ⊆ S) : Probe.doubled Y T = Probe.doubled Y' T :=
    Finset.sum_congr rfl fun i hi => by rw [he i (h hi)]
  unfold Probe.harmonic Probe.signs
  congr 1
  refine Finset.sum_congr rfl fun U hu => ?_
  rw [hd (Finset.mem_powerset.mp hu),hd Finset.sdiff_subset]

def background (g : Graph I E) (W : J → I → ℝ) (S : Finset J) (q : I → ℝ) :=
  average W S (fun Y => Probe.harmonic g Y S q)

theorem split (g : Graph I E) (W : J → I → ℝ) (S : Finset J) (q r : I → ℝ) :
    average W S (fun Y => Probe.terminal g Y S q r) =
    ∑ U ∈ S.powerset, Marks.total W U q r * background g W (S \ U) r := by
  simp only [average,Probe.terminal,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun U hu => detach W (Finset.mem_powerset.mp hu)
    (fun i => q i-r i) _ (fun _ _ he => harmonic_congr g r he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
