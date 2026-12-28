module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Scale

/-!
# The conditional mean at one spacing

One choice of the shifts, for which the conditional covariance is small in
arbitrarily large free regions, gives an observable of the spins in the cubes.
It is even under the mirror, and it replaces the exponential field in every
bounded test at physical height at most 4 t.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open Critical Critical.Interaction Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stiffness.Markov (overlap)
open Stress (position)
open Stress.Fixed Stress.Fixed.Shell
open Slide (Local lower upper)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {f : SpinTest 2} {δ t : ℝ} {a : Spacing}

theorem expField_congr (hS : IsRawField S) (hf : HasCompactSupport ⇑f)
    {σ τ : SpinConfiguration 2} (he : ∀ x c, load z a f x c ≠ 0 → σ x = τ x) :
    expField hS z a f hf σ = expField hS z a f hf τ := by
  obtain ⟨B, R, _, hl⟩ := load_loaded z f hf
  have hT (x : Site) (c : Fin 2) (hx : load z a f x c ≠ 0) : x ∈ (window_finite a R).toFinset :=
    (window_finite a R).mem_toFinset.mpr ((hl a c).support x hx)
  rw [expField_apply, expField_apply, smeared_plane hS a f _ hT, smeared_plane hS a f _ hT,
    plane_sum _ (load z a f) σ, plane_sum _ (load z a f) τ]
  refine congrArg Real.exp (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_)
  by_cases h₀ : load z a f x c = 0
  · rw [h₀, zero_mul, zero_mul]
  · rw [he x c h₀]

theorem expField_local (hS : IsRawField S) (hf : HasCompactSupport ⇑f)
    (hδ : 0 ≤ δ) (hs : ∀ y, f y ≠ 0 → δ ≤ y 0) :
    Local (upper 0 (⌈δ / a.val⌉₊ : ℕ)) (expField hS z a f hf) := by
  obtain ⟨B, R, _, hl⟩ := load_loaded z f hf
  refine Local.of_finite (S := (window_finite a R).toFinset)
    (.of_continuous (expField hS z a f hf).continuous) ?_ ?_
  · intro σ τ he
    exact expField_congr hS hf fun x c hx =>
      he x (Finset.mem_coe.mpr ((window_finite a R).mem_toFinset.mpr ((hl a c).support x hx)))
  · intro σ τ he
    refine expField_congr hS hf fun x c hx => he x ?_
    have h₁ := load_height hs hx
    have h₂ : δ / a.val ≤ (x 0 : ℝ) := by
      rw [div_le_iff₀ a.property, mul_comm]
      exact h₁
    have h₃ : ⌈δ / a.val⌉ ≤ x 0 := Int.ceil_le.mpr h₂
    change ((⌈δ / a.val⌉₊ : ℕ) : ℤ) ≤ x 0
    rwa [Int.natCast_ceil_eq_ceil (div_nonneg hδ a.property.le)]

theorem exists_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasCompactSupport ⇑f) (hs : ∀ y, f y ≠ 0 → δ ≤ y 0) (ht : 0 < t) (hδ : 4 * t ≤ δ)
    {N m : ℕ} {s : Choice N} {ε : ℝ}
    (hε : ∃ᶠ Λ in atTop, (∫ σ, expField hS z a f hf σ * mirrored (expField hS z a f hf) σ
        ∂(XY.freeLaw betaChi Λ).toMeasure) -
      overlap (XY.freeLaw betaChi Λ) (sites a t m s) (expField hS z a f hf)
        (mirrored (expField hS z a f hf)) ≤ ε) :
    ∃ Q : Observable, IsBoundedObservable Q ∧
      DependsOn Q {x | ∃ i : Label N m, ‖position a x - center t s i‖ ≤ cubeSize t N} ∧
      (∀ σ, Q (σ ∘ axisReflection 0 0) = Q σ) ∧
      (∫ σ, Q σ ^ 4 ∂ν.toMeasure) ≤ (∫ σ, expField hS z a f hf σ ^ 4 ∂ν.toMeasure) ∧
      ∀ X : Observable, IsBoundedObservable X → DependsOn X {x | position a x 0 ≤ 4 * t} →
        |∫ σ, X σ * (expField hS z a f hf σ - Q σ) ∂ν.toMeasure| ≤
          √(4 * t / δ * (∫ σ, expField hS z a f hf σ ^ 2 ∂ν.toMeasure) + ε) *
            √(∫ σ, X σ ^ 2 ∂ν.toMeasure) := by
  have ha : 0 < a.val := a.property
  have hδ₀ : 0 < δ := by linarith only [ht, hδ]
  let n := ⌊4 * t / a.val⌋₊
  let D := ⌈δ / a.val⌉₊
  have hD : 0 < D := Nat.ceil_pos.mpr (div_pos hδ₀ ha)
  have h₁ : (n : ℝ) ≤ 4 * t / a.val := Nat.floor_le (by positivity)
  have h₂ : δ / a.val ≤ D := Nat.le_ceil _
  have hn : n ≤ D := by
    have := h₁.trans ((div_le_div_of_nonneg_right hδ ha.le).trans h₂)
    exact_mod_cast this
  have hr : (n : ℝ) / D ≤ 4 * t / δ := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hD) hδ₀]
    have e₁ := (le_div_iff₀ ha).mp h₁
    have e₂ := (div_le_iff₀ ha).mp h₂
    have e₃ := mul_le_mul e₁ e₂ hδ₀.le (by positivity)
    refine le_of_mul_le_mul_right ?_ ha
    linarith only [e₃]
  obtain ⟨Q, hQ, hd, he, h₄, hX⟩ := exists_near hν (expField hS z a f hf) hD hn
    (expField_local hS hf hδ₀.le hs) (S := sites a t m s) (fun x hx => sites_mirror hx)
    (fun x hx => by
      have h := sites_near ht hx
      have h₃ : ((x 0).natAbs : ℝ) ≤ 4 * t / a.val := by
        rw [le_div_iff₀ ha, mul_comm, Nat.cast_natAbs, Int.cast_abs]
        linarith only [h, ht]
      have h₄ := Nat.le_floor h₃
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h₄) hε
  refine ⟨Q, hQ, fun σ τ hh => hd fun x hx => hh x (mem_sites.mp (Finset.mem_coe.mp hx)),
    he, h₄, fun X hb hx => ?_⟩
  refine (hX X hb fun σ τ hh => hx fun x hx' => hh x ?_).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add
      (mul_le_mul_of_nonneg_right hr (integral_nonneg fun σ => sq_nonneg _)) le_rfl))
      (Real.sqrt_nonneg _))
  change a.val * (x 0 : ℝ) ≤ 4 * t at hx'
  change x 0 ≤ (n : ℤ)
  rcases le_or_gt 0 (x 0) with hp | hp
  · have h₃ : ((x 0).toNat : ℝ) ≤ 4 * t / a.val := by
      rw [le_div_iff₀ ha, mul_comm, ← Int.cast_natCast, Int.toNat_of_nonneg hp]
      exact hx'
    have h₄ := Nat.le_floor h₃
    omega
  · omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
