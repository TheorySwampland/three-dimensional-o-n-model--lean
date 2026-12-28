module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Reflect

/-!
# One spacing: the symmetric approximation and its error

An even function is clipped by its fourth moment, replaced by a function which
may be tested from outside, and then by a function of finitely many readings.
The approximation is averaged with its reflection. The evenness of the given
function allows reflecting the test instead.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Current.Lattice.Identify (sampled)
open Current.Lattice.Unique (flip flip_flip)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {E Q V W Z : Observable}
    {A B : Set Site} {C l e ε δ : ℝ}

theorem size_turn (hν : IsFreeBoundaryState betaChi ν) (hV : Measurable V) :
    size ν.toMeasure (fun σ => V (turn σ)) = size ν.toMeasure V :=
  congrArg Real.sqrt (integral_turn hν (hV.pow_const 2))

theorem turn_memLp (hV : IsBoundedObservable V) :
    MemLp (fun σ => V (turn σ)) 2 ν.toMeasure := by
  obtain ⟨M, hM⟩ := hV.2
  exact MemLp.of_bound (hV.1.comp turn_measurable).aestronglyMeasurable M
    (.of_forall fun σ => (Real.norm_eq_abs _).le.trans (hM _))

theorem bounded_memLp (hV : IsBoundedObservable V) : MemLp V 2 ν.toMeasure := by
  obtain ⟨M, hM⟩ := hV.2
  exact MemLp.of_bound hV.1.aestronglyMeasurable M
    (.of_forall fun σ => (Real.norm_eq_abs _).le.trans (hM _))

/-- The second moment by the fourth. -/
theorem size_fourth (hQ : IsBoundedObservable Q) (hC : (∫ σ, Q σ ^ 4 ∂ν.toMeasure) ≤ C) :
    size ν.toMeasure Q ≤ √(√C) := by
  have hq : IsBoundedObservable fun σ => Q σ ^ 2 := by
    obtain ⟨M, hM⟩ := hQ.2
    exact ⟨hQ.1.pow_const 2, M ^ 2, fun σ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM σ) 2⟩
  have h := pair_le (ρ := ν.toMeasure) (bounded_memLp hq)
    (bounded_memLp (V := fun _ => 1) (.of_continuous continuous_const))
  have h₁ : size ν.toMeasure (fun _ => (1 : ℝ)) = 1 := by simp [size]
  have h₂ : size ν.toMeasure (fun σ => Q σ ^ 2) ≤ √C := by
    refine Real.sqrt_le_sqrt ?_
    simpa only [← pow_mul] using hC
  simp only [mul_one, h₁] at h
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (h.trans h₂))

/-- The average with the reflection, at the level l. -/
def balanced (l : ℝ) (W : Observable) : Observable := fun σ => l / 2 * (W σ + W (turn σ))

theorem balanced_bounded (l : ℝ) (hW : IsBoundedObservable W) : IsBoundedObservable (balanced l W) := by
  obtain ⟨M, hM⟩ := hW.2
  refine ⟨(hW.1.add (hW.1.comp turn_measurable)).const_mul _, |l / 2| * (M + M), fun σ => ?_⟩
  rw [balanced, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hM _) (hM _))) (abs_nonneg _)

theorem balanced_size (hν : IsFreeBoundaryState betaChi ν) (hl : 0 ≤ l) (hW : IsBoundedObservable W) :
    size ν.toMeasure (balanced l W) ≤ l * size ν.toMeasure W := by
  have h := size_add (bounded_memLp (ν := ν) hW) (turn_memLp hW)
  rw [size_turn hν hW.1] at h
  refine (size_mul (ρ := ν.toMeasure) (l / 2) fun σ => W σ + W (turn σ)).trans_le ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ l / 2)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem turned_test (hAB : ∀ x ∈ A, axisReflection 0 0 x ∈ B) (hZ : DependsOn Z A) :
    DependsOn (fun σ => Z (turn σ)) B := fun _ _ h => hZ fun x hx => h _ (hAB x hx)

variable (hν : IsFreeBoundaryState betaChi ν) (hQ : IsBoundedObservable Q)
    (hQ₂ : ∀ σ, Q (turn σ) = Q σ) (hC : (∫ σ, Q σ ^ 4 ∂ν.toMeasure) ≤ C) (hl : 0 < l)
    (hV : IsBoundedObservable V) (hW : IsBoundedObservable W)
    (hVs : size ν.toMeasure V ≤ size ν.toMeasure (fun σ => l⁻¹ * Trim.clip l (Q σ)) + ε)
    (hVW : size ν.toMeasure (fun σ => V σ - W σ) ≤ δ)

include hν hQ hC hl hV hW hVs hVW in
theorem combined_size : size ν.toMeasure (balanced l W) ≤ √(√C) + l * (ε + δ) := by
  have hc : MemLp (fun σ => W σ - V σ) 2 ν.toMeasure := (bounded_memLp hW).sub (bounded_memLp hV)
  have h₁ := size_add (bounded_memLp (ν := ν) hV) hc
  have h₂ : size ν.toMeasure (fun σ => W σ - V σ) = size ν.toMeasure fun σ => V σ - W σ := by
    unfold size
    exact congrArg Real.sqrt (integral_congr_ae (.of_forall fun σ => by ring))
  simp only [add_sub_cancel, h₂] at h₁
  have h₃ : size ν.toMeasure (fun σ => l⁻¹ * Trim.clip l (Q σ)) ≤ l⁻¹ * √(√C) := by
    rw [size_mul, abs_of_pos (inv_pos.mpr hl)]
    refine mul_le_mul_of_nonneg_left (le_trans (size_mono (bounded_memLp hQ) fun σ => ?_)
      (size_fourth hQ hC)) (inv_pos.mpr hl).le
    unfold Trim.clip
    grind
  refine (balanced_size hν hl.le hW).trans ?_
  refine (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add (hVs.trans (add_le_add h₃ le_rfl)) hVW))
    hl.le).trans_eq ?_
  field_simp
  ring

include hν hQ hQ₂ hC hl hV hW hVW in
theorem combined_error
    (hE : ∀ Z : Observable, IsBoundedObservable Z → DependsOn Z A →
      |∫ σ, Z σ * (E σ - Q σ) ∂ν.toMeasure| ≤ e * size ν.toMeasure Z)
    (hVe : ∀ Z : Observable, Measurable Z → MemLp Z 2 ν.toMeasure → DependsOn Z B →
      |∫ σ, Z σ * (l⁻¹ * Trim.clip l (Q σ) - V σ) ∂ν.toMeasure| ≤ ε * size ν.toMeasure Z)
    (hAB : A ⊆ B) (hAB' : ∀ x ∈ A, axisReflection 0 0 x ∈ B)
    (hZ : IsBoundedObservable Z) (hd : DependsOn Z A) (he : 0 ≤ e) :
    |∫ σ, Z σ * (E σ - balanced l W σ) ∂ν.toMeasure| ≤
      (e + √C / l + l * (ε + δ)) * size ν.toMeasure Z := by
  let F : Observable := fun σ => l⁻¹ * Trim.clip l (Q σ)
  have hF : IsBoundedObservable F := by
    have h := Trim.bounded_clip hl.le hQ.1
    obtain ⟨M, hM⟩ := h.2
    refine ⟨h.1.const_mul _, |l⁻¹| * M, fun σ => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM σ) (abs_nonneg _)
  have hF₂ (σ) : F (turn σ) = F σ := by simp only [F, hQ₂]
  have hZ' := bounded_memLp (ν := ν) hZ
  have hs := size_nonneg ν.toMeasure Z
  have h₁ : |∫ σ, Z σ * (F σ - V σ) ∂ν.toMeasure| ≤ ε * size ν.toMeasure Z :=
    hVe Z hZ.1 hZ' fun _ _ h => hd fun x hx => h x (hAB hx)
  have h₂ : |∫ σ, Z σ * (F σ - V (turn σ)) ∂ν.toMeasure| ≤ ε * size ν.toMeasure Z := by
    rw [swap_turn hν hZ.1 hF.1 hV.1 hF₂, ← size_turn hν hZ.1]
    exact hVe _ (hZ.1.comp turn_measurable) (turn_memLp hZ) (turned_test hAB' hd)
  have h₃ : |∫ σ, Z σ * (Q σ - Trim.clip l (Q σ)) ∂ν.toMeasure| ≤
      √C / l * size ν.toMeasure Z := by
    have hc := bounded_memLp (ν := ν) (hQ.sub (Trim.bounded_clip hl.le hQ.1))
    refine (pair_le hZ' hc).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (clip_size hl (bounded_memLp ?_) hC) hs
    obtain ⟨M, hM⟩ := hQ.2
    exact ⟨hQ.1.pow_const 2, M ^ 2, fun σ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM σ) 2⟩
  have hvw := hV.sub hW
  have h₄ : |∫ σ, Z σ * (V σ - W σ) ∂ν.toMeasure| ≤ δ * size ν.toMeasure Z := by
    refine (pair_le hZ' (bounded_memLp hvw)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hVW hs
  have h₅ : |∫ σ, Z σ * (V (turn σ) - W (turn σ)) ∂ν.toMeasure| ≤ δ * size ν.toMeasure Z := by
    refine (pair_le hZ' (turn_memLp hvw)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hs
    exact (size_turn hν hvw.1).trans_le hVW
  have hi {G : Observable} (hG : MemLp G 2 ν.toMeasure) : Integrable (fun σ => Z σ * G σ) ν.toMeasure :=
    hZ'.integrable_mul hG
  let q₁ : Observable := fun σ => Z σ * (F σ - V σ)
  let q₂ : Observable := fun σ => Z σ * (F σ - V (turn σ))
  let q₃ : Observable := fun σ => Z σ * (V σ - W σ)
  let q₄ : Observable := fun σ => Z σ * (V (turn σ) - W (turn σ))
  let q₀ : Observable := fun σ => Z σ * (Q σ - Trim.clip l (Q σ))
  have k₀ : Integrable q₀ ν.toMeasure := hi (bounded_memLp (hQ.sub (Trim.bounded_clip hl.le hQ.1)))
  have k₁ : Integrable q₁ ν.toMeasure := hi (bounded_memLp (hF.sub hV))
  have k₂ : Integrable q₂ ν.toMeasure := hi ((bounded_memLp hF).sub (turn_memLp hV))
  have k₃ : Integrable q₃ ν.toMeasure := hi (bounded_memLp hvw)
  have k₄ : Integrable q₄ ν.toMeasure := hi (turn_memLp hvw)
  have hB : (∫ σ, Z σ * (Q σ - balanced l W σ) ∂ν.toMeasure) =
      (∫ σ, q₀ σ ∂ν.toMeasure) + l / 2 * ((∫ σ, q₁ σ ∂ν.toMeasure) + (∫ σ, q₂ σ ∂ν.toMeasure) +
        (∫ σ, q₃ σ ∂ν.toMeasure) + ∫ σ, q₄ σ ∂ν.toMeasure) := by
    have k₅ : Integrable (fun σ => q₁ σ + q₂ σ) ν.toMeasure := k₁.add k₂
    have k₆ : Integrable (fun σ => q₁ σ + q₂ σ + q₃ σ) ν.toMeasure := k₅.add k₃
    have k₇ : Integrable (fun σ => q₁ σ + q₂ σ + q₃ σ + q₄ σ) ν.toMeasure := k₆.add k₄
    rw [← integral_add k₁ k₂, ← integral_add k₅ k₃, ← integral_add k₆ k₄, ← integral_const_mul,
      ← integral_add k₀ (k₇.const_mul _)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have hc : Trim.clip l (Q σ) = l * F σ := (mul_inv_cancel_left₀ hl.ne' _).symm
    simp only [q₀, q₁, q₂, q₃, q₄, balanced, hc]
    ring
  have hB' : |∫ σ, Z σ * (Q σ - balanced l W σ) ∂ν.toMeasure| ≤
      (√C / l + l * (ε + δ)) * size ν.toMeasure Z := by
    rw [hB]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (half_pos hl)]
    have h₆ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₄)) h₅)
    refine (add_le_add h₃ (mul_le_mul_of_nonneg_left h₆ (half_pos hl).le)).trans_eq ?_
    ring
  have hcb : Integrable (fun σ => Z σ * (Q σ - balanced l W σ)) ν.toMeasure :=
    hi (bounded_memLp (hQ.sub (balanced_bounded l hW)))
  by_cases hA : Integrable (fun σ => Z σ * (E σ - Q σ)) ν.toMeasure
  · have h₇ : (∫ σ, Z σ * (E σ - balanced l W σ) ∂ν.toMeasure) =
        (∫ σ, Z σ * (E σ - Q σ) ∂ν.toMeasure) + ∫ σ, Z σ * (Q σ - balanced l W σ) ∂ν.toMeasure := by
      rw [← integral_add hA hcb]
      exact integral_congr_ae (.of_forall fun σ => by ring)
    rw [h₇]
    exact ((abs_add_le _ _).trans (add_le_add (hE Z hZ hd) hB')).trans_eq (by ring)
  · have h₇ : ¬ Integrable (fun σ => Z σ * (E σ - balanced l W σ)) ν.toMeasure := fun hh => hA (by
      refine (hh.sub hcb).congr (.of_forall fun σ => ?_)
      change Z σ * (E σ - balanced l W σ) - Z σ * (Q σ - balanced l W σ) = Z σ * (E σ - Q σ)
      ring)
    rw [integral_undef h₇, abs_zero]
    have h₈ := (abs_nonneg _).trans hB'
    have h₉ : 0 ≤ e * size ν.toMeasure Z := mul_nonneg he hs
    linarith only [h₈, h₉]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
