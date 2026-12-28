module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Table

/-! Allow the error in the single-leg estimate to depend on all
physical positions. It is its absolute sampling average that has to
be bounded, before any common scalar is subtracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory Discrete Stress.Fixed
open Speed (exponential)
open Tail (cells Coordinate gradient covers_iff gradient_eq)

variable {a : Spacing} {n r : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {P : Partition a} {U : Raw} {l : Fin n → Fin 2} {X : Finset (Fin n → Site)}
    {w G : (Fin n → Site) → ℝ} {b : ℝ → ℝ} {t₀ t κ τ L C E F B η K Q : ℝ}

def Test (P : Partition a) (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw)
    (l : Fin n → Fin 2) (X : Finset (Fin n → Site)) (w G : (Fin n → Site) → ℝ)
    (b : ℝ → ℝ) (t₀ t κ τ L C E : ℝ) : Prop :=
  ∃ W : Window n,
    (∀ x ∈ X, ∀ y ∈ cells P W x, ∀ c : Channel,
      Coordinate P W x y (fun d => if d = c then 1 else 0)) ∧
    |∑ x ∈ X, w x * (velocity ν l x - gradient ν a U l W x)| ≤ C * E ∧
    ∀ x ∈ X, ∀ j k, k ∈ P.levels → ∀ z ∈ (P.shell k).offsets,
      ∃ s ≥ t₀, |s - t| ≤ k * τ + L ∧
        |(P.shell k).r ^ 3 * (P.shell k).length * (W.mask x j k z *
            Discrete.moment ν l x (observable a U (P.channel k)) (P.anchor k (x j) + z)) -
          (P.shell k).b z * spinMoment ν l x| ≤
          C * G x * ((b s + E) * Real.exp (-κ * (k * τ)))

theorem Test.wall {V : ℝ → Raw}
    (h : Test P ν (V t) l X w G (price (V t)) t₀ t κ τ L C E)
    (hC : 0 ≤ C) (hG : ∀ x ∈ X, 0 ≤ G x) (hE : E ≤ F)
    (hu : ∀ i j, Measurable (fun σ => V t σ i j))
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V s σ i j))
    (hd : ∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L → price (V t - V s) s + E ≤ F) :
    Test P ν (V t) l X w G (signal V) t₀ t κ τ L C F := by
  obtain ⟨W, hc, hw, hl⟩ := h
  refine ⟨W, hc, hw.trans (mul_le_mul_of_nonneg_left hE hC), ?_⟩
  intro x hx j k hk z hz
  obtain ⟨s, hs, hg, hb⟩ := hl x hx j k hk z hz
  have ht : price (V t) s + E ≤ signal V s + F := by
    refine (add_le_add (price_le hu (hv s hs) s) le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (hd k hk s hs hg)
  exact ⟨s, hs, hg, hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le) (mul_nonneg hC (hG x hx)))⟩

theorem Test.estimate (h : Test P ν U l X w G b t₀ t κ τ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r K)
    (hη : 0 ≤ η) (hκ : η < κ) (hτ : 0 < τ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hG : ∀ x ∈ X, 0 ≤ G x) (hQ : ∑ x ∈ X, |w x| * G x ≤ Q) :
    |(∑ x ∈ X, w x * velocity ν l x) -
      n * P.common * (∑ x ∈ X, w x * spinMoment ν l x)| ≤ C * E +
      n * 27 * (1 - ratio κ η τ)⁻¹ * (C * Real.exp (η * L) * (exponential b t₀ η t + E)) * Q := by
  obtain ⟨W, hc, hw, hl⟩ := h
  let T := P.insertion U
  let q := ratio κ η τ
  let H := exponential b t₀ η t
  let D := C * Real.exp (η * L) * (H + E)
  have hH : 0 ≤ H := Speed.exponential_nonneg hη hb hB t
  have hD : 0 ≤ D := by unfold D; positivity
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := ratio_lt hκ hτ
  have hq₁ := sub_pos.mpr hq'
  have he (x) (hx : x ∈ X) :
      gradient ν a U l W x = T.total (T.reading ν l W.mask x) := by
    rw [gradient_eq, cutoff a (W.χ x) (W.v x) l x hν hU (W.finite x)]
    exact (P.expand W x ((covers_iff _ _ _).mpr (hc x hx))
      (fun c => Discrete.moment ν l x (observable a U c))).symm
  have hp (x) (hx : x ∈ X) :
      |gradient ν a U l W x - n * P.common * spinMoment ν l x| ≤
        n * 27 * (1 - q)⁻¹ * (D * G x) := by
    rw [he x hx]
    apply T.total_bound _ hq.le hq' (mul_nonneg hD (hG x hx))
    intro j k hk z hz
    obtain ⟨s, hs, hd, hlocal⟩ := hl x hx j k hk z hz
    refine hlocal.trans ((mul_le_mul_of_nonneg_left (local_signal hη hb hB hE κ hs hd)
      (mul_nonneg hC (hG x hx))).trans_eq ?_)
    unfold D H q
    ring
  refine (abs_sub_le _ (∑ x ∈ X, w x * gradient ν a U l W x) _).trans (add_le_add ?_ ?_)
  · simpa only [mul_sub, Finset.sum_sub_distrib] using hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ
    (show 0 ≤ (n : ℝ) * 27 * (1 - q)⁻¹ * D by positivity))
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [mul_left_comm ((n : ℝ) * P.common), ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
end
