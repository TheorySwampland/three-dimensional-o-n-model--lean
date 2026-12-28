module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Experiment
import Mathlib.Tactic.Linarith

/-! Upper semicontinuity of the intrinsic constant. A common upper
bound on the integrated loop discrepancy over a finite interval
controls the initial value by the positive delay comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X}
  {D : Delay} {C : ℝ} {F U : X → ℝ → ℝ} {E : Experiment K}

/-- Uniformity in the endpoint follows from time monotonicity and
upper semicontinuity in the field at each fixed endpoint. -/
private theorem uniform_balance (hf : ∀ P ∈ K, Trace (F P) (U P) C)
    (hr : ∀ P ∈ K, E.Reports D P (F P) (U P)) {P : X} (hP : P ∈ K)
    (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q in 𝓝[K] P, ∀ t ∈ Icc 0 T,
      D.balance (F Q) (U Q) C t < D.balance (F P) (U P) C t + ε := by
  let B Q := D.balance (F Q) (U Q) C
  have hc : Continuous (B P) := (hf P hP).continuous_balance D
  let A := {z : X × ℝ | B z.1 z.2 < B P z.2 + ε}
  have ha (x : ℝ) : A ∈ 𝓝[K] P ×ˢ 𝓝 x := by
    have hl : Tendsto (B P) (𝓝[<] x) (𝓝 (B P x)) :=
      (hc.tendsto x).mono_left nhdsWithin_le_nhds
    obtain ⟨b, hb, hval⟩ := (eventually_mem_nhdsWithin.and
      (hl.eventually_lt_const (lt_add_of_pos_right _ (half_pos he)))).exists
    have hq : ∀ᶠ Q in 𝓝[K] P, B Q b < B P x + ε / 2 :=
      Experiment.upper_balance hf hr b P hP _ hval
    have ht : ∀ᶠ t in 𝓝 x, B P x - ε / 2 < B P t :=
      (hc.tendsto x).eventually_const_lt (sub_lt_self _ (half_pos he))
    refine mem_prod_iff.mpr ⟨_, eventually_mem_nhdsWithin.and hq, _,
      (eventually_gt_nhds (show b < x from hb)).and ht, ?_⟩
    rintro ⟨Q, t⟩ ⟨⟨hQ, hQ'⟩, hbt, ht'⟩
    have hm : B Q t ≤ B Q b := (hf Q hQ).antitone_balance D hbt.le
    change B Q t < B P t + ε
    linarith only [hm, hQ', ht']
  have hw : A ∈ 𝓝[K] P ×ˢ 𝓝ˢ (Icc 0 T) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall (fun x _ => ha x)
  obtain ⟨V, hV, W, hW, hvw⟩ := mem_prod_iff.mp hw
  filter_upwards [hV] with Q hQ t ht
  exact hvw (a := (Q, t)) ⟨hQ, subset_of_mem_nhdsSet hW ht⟩

/-- The signed radial derivative disappears by positivity of the delay
law and its exact exponential moment. No continuity of the radial speed
as a function of the field is used. -/
theorem upper_initial (hC : 0 ≤ C) (hf : ∀ P ∈ K, Trace (F P) (U P) C)
    (hr : ∀ P ∈ K, E.Reports D P (F P) (U P)) :
    UpperSemicontinuousOn (fun P => F P 0) K := by
  intro P hP b hb
  let ε := (b - F P 0) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hb)
  obtain ⟨T, _, hT⟩ := D.no_surplus (add_nonneg hC hC) he
  filter_upwards [self_mem_nhdsWithin, uniform_balance hf hr hP T (mul_pos D.positive he)]
    with Q hQ hbound
  change F Q 0 < b
  by_contra! hbad
  let g (t : ℝ) := F Q t - F P t
  have hg : Continuous g := (hf Q hQ).continuous.sub (hf P hP).continuous
  have hgb (t : ℝ) : |g t| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add ((hf Q hQ).bound t) ((hf P hP).bound t))
  apply hT g hg hgb
  intro t ht
  have h₁ := ((hf Q hQ).balance_sub (hf P hP) D ht.1).symm.trans_lt
    (sub_lt_iff_lt_add'.mpr (hbound t ht))
  have h₂ : ε + ε ≤ F Q 0 - F P 0 := by
    rw [show ε + ε = b - F P 0 from add_halves _]
    exact sub_le_sub hbad le_rfl
  have h₃ := mul_le_mul_of_nonneg_left h₂ D.positive.le
  dsimp only [g]
  linarith only [h₁, h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
