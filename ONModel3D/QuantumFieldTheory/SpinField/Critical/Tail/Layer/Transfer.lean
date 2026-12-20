module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Compare

/-! The full periodic transfer estimate, with an arbitrary positive
truncation tolerance ε. Only the logarithmic dimension D depends on the
cutoff. It is chosen before the dyadic length and the number of blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics
open scoped Topology InnerProductSpace

variable {Y J : Type} [TopologicalSpace Y] [CompactSpace Y] [Fintype J]
  {n l M : ℕ} {β ε : ℝ}

omit [CompactSpace Y] in
theorem exponential_positive (β : ℝ) (c : J → C(Y,ℝ)) : Positive (DotKernel.exponential β c) :=
  fun _ _ => Real.exp_pos _

theorem partial_transfer [DecidableEq J] (hβ : 0 < β) (c : J → C(Y,ℝ))
    (p : Fin n → J) (q : Fin l → J) (hp : n < M) (hq : l < M)
    (t : ℝ) (k m : ℕ) {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [CompactSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {U : X → ℝ} {R : X → Fin m → Y}
    (hU : Continuous U) (hR : Continuous R) :
    periodicIntegral μ (2^(k+2)) U R
      (evaluate (perturb (partialKernel β c M) (term β c p) (term β c q) t)) ≤
      (Fintype.card (Index J M) : ℝ)^m * Real.exp ((2^(k+2) : ℝ) * m * (2*t^2)) *
        periodicIntegral μ (2^(k+2)) U R (evaluate (partialKernel β c M)) := by
  have hb := blocks_transfer μ hU hR (continuous_feature β c M)
    (select p hp) (select q hq) t (k+1)
  have he : link (feature β c M) (twist (select p hp) (select q hq) t) =
      evaluate (perturb (partialKernel β c M) (term β c p) (term β c q) t) :=
    funext fun x => funext fun y => link_select hβ c p q hp hq t x y
  have he' : link (feature β c M) 1 = evaluate (partialKernel β c M) :=
    funext fun x => funext fun y => link_identity hβ c M x y
  rw [he,he',size_select,size_select,mul_one,mul_one] at hb
  exact (le_abs_self _).trans hb

theorem transfer (hβ : 0 < β) (c : J → C(Y,ℝ))
    (p : Fin n → J) (q : Fin l → J) (t : ℝ)
    (ht : Positive (perturb (DotKernel.exponential β c) (term β c p) (term β c q) t))
    (hε : 0 < ε) :
    ∃ D : ℝ, ∀ (k m : ℕ) {X : Type} [MeasurableSpace X] [TopologicalSpace X]
      [SecondCountableTopology X] [CompactSpace X] [OpensMeasurableSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] {U : X → ℝ} {R : X → Fin m → Y},
      Continuous U → (∀ x, 0 ≤ U x) → Continuous R →
      periodicIntegral μ (2^(k+2)) U R
        (evaluate (perturb (DotKernel.exponential β c) (term β c p) (term β c q) t)) ≤
        Real.exp (m * D + (2^(k+2) : ℝ) * m * (2*t^2 + ε)) *
          periodicIntegral μ (2^(k+2)) U R (evaluate (DotKernel.exponential β c)) := by
  classical
  have hA := partialKernel_tendsto β c
  have he := (exponential_positive β c).compare hA (half_pos hε)
  have he' := ht.compare (perturb_tendsto hA _ _ t) (half_pos hε)
  obtain ⟨M,⟨hM,_,h₁⟩,⟨_,h₂,_⟩,hp,hq⟩ :=
    (he.and (he'.and ((eventually_gt_atTop n).and (eventually_gt_atTop l)))).exists
  let d : ℝ := Fintype.card (Index J M)
  have hd : 0 < d := by
    let _ : Nonempty (Index J M) := ⟨⟨⟨n,hp⟩,p⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Real.log d,?_⟩
  intro k m X _ _ _ _ _ μ _ U R hU hu hR
  have hleft := integral_compare μ hU hu hR ht h₂ (2^(k+2))
  have hright := integral_compare μ hU hu hR hM h₁ (2^(k+2))
  have hmid := partial_transfer hβ c p q hp hq t k m μ hU hR
  refine hleft.trans ((mul_le_mul_of_nonneg_left (hmid.trans
    (mul_le_mul_of_nonneg_left hright (by positivity))) (Real.exp_pos _).le).trans_eq ?_)
  push_cast
  let a := (2^(k+2) : ℝ) * m
  have hc : Real.exp (m * Real.log d + a * (2*t^2 + ε)) =
      Real.exp (a * (ε/2)) * (d^m * Real.exp (a * (2*t^2))) * Real.exp (a * (ε/2)) := by
    rw [show d^m = Real.exp (m * Real.log d) by rw [Real.exp_natCast_mul,Real.exp_log hd]]
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [hc]
  simp only [a,d,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
