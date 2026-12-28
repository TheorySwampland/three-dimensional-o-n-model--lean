module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Peel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Linear

/-!
# Uniform splitting with arbitrary remaining labels

For labels in the basis this is the separation of one pair. Both sides
expand linearly in the remaining polarizations, with fixed coefficients.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B r : ℝ} {n : ℕ}

/-- Positions of basis currents and basis spins. -/
private abbrev Cur (b : Fin n → Symbol) : Type := {i : Fin n // (b i).isRight = true}
private abbrev Spi (b : Fin n → Symbol) : Type := {i : Fin n // ¬ (b i).isRight = true}

private def first (b : Fin n → Symbol) : Option (Cur b) ⊕ Spi b ≃ Fin (n+1) :=
  ({ toFun := Sum.elim (fun c => c.map Sum.inl) fun s => some (Sum.inr s)
     invFun := fun o => o.elim (Sum.inl none) (Sum.elim (fun c => Sum.inl (some c)) Sum.inr)
     left_inv := by rintro ((_ | c) | s) <;> rfl
     right_inv := by rintro (_ | c | s) <;> rfl } : Option (Cur b) ⊕ Spi b ≃
      Option (Cur b ⊕ Spi b)).trans
    ((Equiv.optionCongr (Equiv.sumCompl fun i => (b i).isRight = true)).trans
      (finSuccEquiv n).symm)

private def second (b : Fin n → Symbol) : Cur b ⊕ (Fin 2 ⊕ Spi b) ≃ Fin (n+2) :=
  ({ toFun := Sum.elim (fun c => some (some (Sum.inl c)))
       (Sum.elim ![none, some none] fun s => some (some (Sum.inr s)))
     invFun := fun o => o.elim (Sum.inr (Sum.inl 0)) fun o => o.elim (Sum.inr (Sum.inl 1))
       (Sum.elim Sum.inl fun s => Sum.inr (Sum.inr s))
     left_inv := by
       rintro (c | k | s)
       · rfl
       · fin_cases k <;> rfl
       · rfl
     right_inv := by rintro (_ | _ | c | s) <;> rfl } : Cur b ⊕ (Fin 2 ⊕ Spi b) ≃
      Option (Option (Cur b ⊕ Spi b))).trans
    ((Equiv.optionCongr ((Equiv.optionCongr
      (Equiv.sumCompl fun i => (b i).isRight = true)).trans (finSuccEquiv n).symm)).trans
        (finSuccEquiv (n+1)).symm)

private def colors (b : Fin n → Symbol) (s : Spi b) : Fin 2 := Sum.elim id (fun _ => 0) (b s.val)
private def axes (b : Fin n → Symbol) (c : Cur b) : Point 2 :=
  axis (Sum.elim (fun _ => 0) id (b c.val))

private theorem label_current (b : Fin n → Symbol) (c : Cur b) :
    basisLabel (b c.val) = .inr ((), axes b c) := by
  obtain ⟨i, hi⟩ := Sum.isRight_iff.mp c.2
  simp [axes, hi, basisLabel, vector]

private theorem label_spin (b : Fin n → Symbol) (s : Spi b) :
    basisLabel (b s.val) = spin (colors b s) := by
  rcases hb : b s.val with a | i
  · simp [colors, hb, basisLabel]
  · exact absurd (by rw [hb]; rfl) s.2

private theorem basis_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (b : Fin n → Symbol) {u : Point 2} (hu : radius u = 1)
    {A : Set (Point 2 × Config 2 n)} (hA : IsCompact A)
    (hi : ∀ w ∈ A, Injective (Fin.cons w.1 w.2)) :
    TendstoUniformlyOn (fun r (w : Point 2 × Config 2 n) =>
        splitPair (kernel K Δ B) Δ B r u w.1 (basisLabel ∘ b) w.2)
      (fun w => kernel K Δ B (n+1) (Fin.cons (.inr ((), u)) (basisLabel ∘ b)) (Fin.cons w.1 w.2))
      (𝓝[>] 0) A := by
  have ha : ∀ c, radius (axes b c) = 1 := fun c => radius_axis _
  let E := fun w : Point 2 × Config 2 n => (Fin.cons w.1 w.2 : Config 2 (n+1)) ∘ first b
  have hE : Continuous E := by
    refine continuous_pi fun k => ?_
    have hc : Continuous fun w : Point 2 × Config 2 n => (Fin.cons w.1 w.2 : Config 2 (n+1)) :=
      continuous_pi fun i => by
        cases i using Fin.cases with
        | zero => exact continuous_fst
        | succ i => exact (continuous_apply i).comp continuous_snd
    exact (continuous_apply (first b k)).comp hc
  have hEi : ∀ x ∈ E '' A, Injective x := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hi w hw).comp (first b).injective
  have hl := value_peel hν hS h ht B (colors b) hu ha (hA.image hE) hEi
  obtain ⟨a, _, ha₀, _, _, hs⟩ := compact_apart (hA.image hE) hEi
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha₀)] with r hd hr hra w hw
  have hr₀ : 0 < r := hr
  have hx := hd (E w) ⟨w, hw, rfl⟩
  have ho : Injective (opened r u (E w)) :=
    opened_injective hu hr₀ hra ((hs _ ⟨w, hw, rfl⟩).1.mono (by linarith))
  let y : Config 2 (n+2) := Fin.cons (w.1 - r • u) (Fin.cons (w.1 + r • u) w.2)
  have hy : y ∘ second b = opened r u (E w) := by
    funext k
    rcases k with c | k | s
    · rfl
    · fin_cases k <;> rfl
    · rfl
  have hyi : Injective y := by
    rw [← hy] at ho
    exact (Equiv.injective_comp (second b) y).mp ho
  have h₁ := kernel_eq hν hS h ht B (first b) (u := adjoin u (axes b))
    (by rintro (_ | c); exacts [hu, ha c]) (colors b)
    (l := Fin.cons (.inr ((), u)) (basisLabel ∘ b))
    (by rintro (_ | c); exacts [rfl, label_current b c]) (fun s => label_spin b s) (hi w hw)
  have h₂ (p : Fin 2 → Fin 2) := kernel_eq hν hS h ht B (second b) ha (Sum.elim p (colors b))
    (l := Fin.cons (spin (p 0)) (Fin.cons (spin (p 1)) (basisLabel ∘ b)))
    (fun c => label_current b c)
    (by
      rintro (k | s)
      · fin_cases k <;> rfl
      · exact label_spin b s) hyi
  rw [hy] at h₂
  have h₃ := h₂ ![0, 1]
  have h₄ := h₂ ![1, 0]
  have he : splitPair (kernel K Δ B) Δ B r u w.1 (basisLabel ∘ b) w.2 = strength Δ B r *
      (value K Δ B (Sum.elim ![0, 1] (colors b)) (axes b) (opened r u (E w)) -
        value K Δ B (Sum.elim ![1, 0] (colors b)) (axes b) (opened r u (E w))) := by
    rw [← h₃, ← h₄]
    rfl
  rw [h₁, he]
  exact hx

/-- One current splits uniformly against any other insertions. -/
theorem kernel_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    HasUniformSplitting (kernel K Δ B) Δ B := by
  intro n l u hu A hA hi
  let c := fun b : Fin n → Symbol => ∏ i, component (l i) (b i)
  let N := ∑ b, |c b|
  have hN : 0 ≤ N := Finset.sum_nonneg fun b _ => abs_nonneg _
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hb (b : Fin n → Symbol) := Metric.tendstoUniformlyOn_iff.mp
    (basis_uniform hν hS h ht B b hu hA hi) (ε/(N+1)) (by positivity)
  filter_upwards [eventually_all.mpr hb] with r hr w hw
  have h₁ := kernel_tail K Δ B (.inr ((), u)) (Fin.cons w.1 w.2) l
  have h₂ : splitPair (kernel K Δ B) Δ B r u w.1 l w.2 =
      ∑ b, c b * splitPair (kernel K Δ B) Δ B r u w.1 (basisLabel ∘ b) w.2 := by
    simp only [splitPair]
    have h₃ := kernel_tail_two K Δ B (spin 0) (spin 1)
      (Fin.cons (w.1 - r • u) (Fin.cons (w.1 + r • u) w.2)) l
    have h₄ := kernel_tail_two K Δ B (spin 1) (spin 0)
      (Fin.cons (w.1 - r • u) (Fin.cons (w.1 + r • u) w.2)) l
    beta_reduce at h₃ h₄
    rw [h₃, h₄, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [c]; ring
  beta_reduce at h₁
  rw [h₁, h₂, dist_eq_norm, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (b := N * (ε/(N+1))) ?_ ?_
  · rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hr b w hw).le (abs_nonneg _)
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith

theorem kernel_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    HasSingleSplitting (kernel K Δ B) Δ B := (kernel_uniform hν hS h ht B).single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
