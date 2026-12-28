module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Exit

/-!
# The conditional covariance at one spacing

With enough layers and a large enough grid, some choice of the shifts makes
the conditional covariance of the exponential field and its mirror image at
most a constant times t in arbitrarily large free regions. The constant
depends on the test only, and the bound holds for every small spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open Critical Critical.Interaction Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stiffness.Markov (overlap)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open NonGaussian.Threshold (betaChi_pos axial_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {f : SpinTest 2} {δ : ℝ}

/-- If each index is excluded eventually, some event fails for all of them. -/
theorem pigeon {ι α : Type*} [Finite ι] {l : Filter α} [l.NeBot] {P : ι → α → Prop}
    (h : ∀ᶠ x in l, ∃ i, P i x) : ∃ i, ∃ᶠ x in l, P i x := by
  by_contra! hn
  have he : ∀ᶠ x in l, ∀ i, ¬P i x := eventually_all.mpr hn
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := (h.and he).exists
  exact hx i hi

theorem norm_mirror_le (x : Site) : ‖axisReflection 0 0 x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  have hk := norm_le_pi_norm x k
  by_cases h : k = 0
  · subst k
    simpa only [axisReflection, Function.update_self, zero_sub, norm_neg] using hk
  · simpa only [axisReflection, Function.update_of_ne h] using hk

theorem window_box {a : Spacing} {R : ℝ} {x : Site} (hx : a.val * ‖x‖ ≤ R) :
    x ∈ box ⌊|R| / a.val⌋₊ := by
  refine (Pressure.box_mem_iff _ _).mpr fun i => ?_
  have h₁ : (((x i).natAbs : ℕ) : ℝ) ≤ |R| / a.val := by
    rw [le_div_iff₀ a.property, mul_comm, Nat.cast_natAbs, Int.cast_abs]
    refine (mul_le_mul_of_nonneg_left ?_ a.property.le).trans (hx.trans (le_abs_self R))
    rw [← Int.norm_eq_abs]
    exact norm_le_pi_norm x i
  have h₂ := Nat.le_floor h₁
  omega

theorem load_height (hs : ∀ y, f y ≠ 0 → δ ≤ y 0) {a : Spacing} {x : Site} {c : Fin 2}
    (hx : load z a f x c ≠ 0) : δ ≤ a.val * (x 0 : ℝ) :=
  hs (fun i => a.val * (x i : ℝ)) fun h => hx (by
    unfold load
    rw [h]
    exact mul_zero _)

theorem load_mirror {B R : ℝ} {a : Spacing} {c : Fin 2}
    (h : Loaded z a B R fun x => load z a f x c) :
    Loaded z a B R fun x => load z a f (axisReflection 0 0 x) c where
  bound x := h.bound _
  support x hx := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ a.property.le) (h.support _ hx)
    have := norm_mirror_le (axisReflection 0 0 x)
    rwa [mirror_mirror] at this

theorem scale_defect (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hf : HasCompactSupport ⇑f)
    (hs : ∀ y, f y ≠ 0 → δ ≤ y 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (N : ℕ), 0 < t → 4 * t ≤ δ → 0 < N →
      C * (99 / 100 : ℝ) ^ N ≤ t ^ 2 / 2 → ∃ m : ℕ, ∀ᶠ a : Spacing in atBot,
        ∃ s : Choice N, ∃ᶠ Λ in atTop,
          (∫ σ, expField hS z a f hf σ * mirrored (expField hS z a f hf) σ
              ∂(XY.freeLaw betaChi Λ).toMeasure) -
            overlap (XY.freeLaw betaChi Λ) (sites a t m s) (expField hS z a f hf)
              (mirrored (expField hS z a f hf)) ≤ C * t := by
  obtain ⟨B, R, hB, hl⟩ := load_loaded z f hf
  obtain ⟨V, hV, hv⟩ := variance_uniform hν hS h hB R
  let c₀ : ℝ := 4 * Real.exp (5184 * V)
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨V + 2 * c₀, by positivity, fun t N ht hδ hN hp => ?_⟩
  let r := cubeSize t N
  have hr : 0 < r := cubeSize_pos ht hN
  let m₀ : ℝ := 2 * B * (2 * |R| + 1) ^ 3
  have hm₀ : 0 ≤ m₀ := by positivity
  obtain ⟨L, hL, hx⟩ := axial_small hν hS h
    (η := t ^ 2 / (24 * (m₀ ^ 2 + 1))) (by positivity)
  let L' := L + 2 * |R|
  have hL' : 0 < L' := by positivity
  let m := ⌈(L' + 1) / (10 * r)⌉₊
  refine ⟨m, ?_⟩
  filter_upwards [hv, hx, eventually_le_atBot (⟨r, hr⟩ : Spacing),
    eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with a h₁ h₂ h₃ h₄
  have ha : 0 < a.val := a.property
  have h₃' : a.val ≤ r := h₃
  have h₄' : a.val ≤ 1 := h₄
  let k := ⌈L' / a.val⌉₊
  have hk : L' ≤ a.val * k := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hk' : a.val * k ≤ 10 * r * m := by
    have e₁ := (Nat.ceil_lt_add_one (div_nonneg hL'.le ha.le)).le
    have e₂ := mul_le_mul_of_nonneg_left e₁ ha.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne'] at e₂
    have e₃ := (div_le_iff₀ (by positivity : 0 < 10 * r)).mp (Nat.le_ceil ((L' + 1) / (10 * r)))
    linarith only [e₂, e₃, h₄']
  have hb : 2 * ⌊|R| / a.val⌋₊ ≤ k := by
    have e₁ := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (abs_nonneg R) ha.le))
    have e₂ : ((2 * ⌊|R| / a.val⌋₊ : ℕ) : ℝ) * a.val ≤ (k : ℝ) * a.val := by
      push_cast
      have : L' = L + 2 * |R| := rfl
      linarith only [e₁, hk, this, hL]
    exact_mod_cast (mul_le_mul_iff_left₀ ha).mp e₂
  let p (x : Site) := load z a f x
  let q (x : Site) := load z a f (axisReflection 0 0 x)
  have hp₁ (x : Site) (c : Fin 2) (hc : p x c ≠ 0) :
      x ∈ box ⌊|R| / a.val⌋₊ ∧ t ≤ a.val * (x 0 : ℝ) :=
    ⟨window_box ((hl a c).support x hc), by linarith only [load_height hs hc, hδ, ht]⟩
  have hq₁ (x : Site) (c : Fin 2) (hc : q x c ≠ 0) :
      x ∈ box ⌊|R| / a.val⌋₊ ∧ δ ≤ -(a.val * (x 0 : ℝ)) := by
    refine ⟨window_box ((load_mirror (hl a c)).support x hc), ?_⟩
    have := load_height hs hc
    rw [axisReflection, Function.update_self, zero_sub, Int.cast_neg, mul_neg] at this
    exact this
  have hq₂ (x : Site) (c : Fin 2) (hc : q x c ≠ 0) :
      x ∈ box ⌊|R| / a.val⌋₊ ∧ (x 0 : ℝ) ≤ 0 := by
    refine ⟨(hq₁ x c hc).1, ?_⟩
    have e₁ := (hq₁ x c hc).2
    by_contra! hn
    have := mul_pos ha hn
    linarith only [e₁, this, hδ, ht]
  refine pigeon ?_
  filter_upwards [exists_choice hν ht h₃' hb hk' hp₁ hq₂,
    eventually_ge_atTop (box ⌊|R| / a.val⌋₊)] with Λ hc hΛ
  obtain ⟨s, hs'⟩ := hc
  refine ⟨s, ?_⟩
  let g := freeGraph betaChi_pos.le Λ
  have hv₁ := h₁ Λ p q (hl a) fun c => load_mirror (hl a c)
  have hv₂ := (response_sum g (fun x : ↥Λ => p x.val) fun x => q x.val).trans hv₁
  have hz : 0 < (z a).val := (z a).property
  have hP := size_total h₄' hB.le Λ (hl a)
  have hQ := size_total h₄' hB.le Λ fun c => load_mirror (hl a c)
  have hn₁ : 0 ≤ ∑ x : ↥Λ, size (fun x : ↥Λ => p x.val) x :=
    Finset.sum_nonneg fun x _ => size_nonneg _ x
  have hn₂ : 0 ≤ ∑ x : ↥Λ, size (fun x : ↥Λ => q x.val) x :=
    Finset.sum_nonneg fun x _ => size_nonneg _ x
  have hx₁ := h₂ k ((le_add_of_nonneg_right (by positivity)).trans hk)
  have hx₂ := axial_nonneg hν k
  have hX : crossing g (observedSites Λ (sites a t m s)) (fun x => p x.val) (fun x => q x.val) ≤
      t ^ 2 := by
    refine hs'.trans ?_
    have e₁ : (99 / 100 : ℝ) ^ N * (∑ x : ↥Λ, ∑ y : ↥Λ, size (fun x : ↥Λ => p x.val) x *
        size (fun x : ↥Λ => q x.val) y * NonGaussian.Bridge.response g 1 x y) ≤ t ^ 2 / 2 := by
      refine (mul_le_mul_of_nonneg_left hv₂ (by positivity)).trans (le_trans ?_ hp)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [hc₀]) (by positivity)
    have e₂ : 12 * NonGaussian.Threshold.axial ν k *
        ((∑ x : ↥Λ, size (fun x : ↥Λ => p x.val) x) *
          ∑ x : ↥Λ, size (fun x : ↥Λ => q x.val) x) ≤ t ^ 2 / 2 := by
      have e₃ := mul_le_mul hP hQ hn₂ (hn₁.trans hP)
      have e₄ := mul_le_mul_of_nonneg_left e₃ (by positivity :
        0 ≤ 12 * NonGaussian.Threshold.axial ν k)
      have e₅ := mul_le_mul_of_nonneg_left hx₁ (by positivity : 0 ≤ 12 * m₀ ^ 2)
      have e₆ : 12 * m₀ ^ 2 * (t ^ 2 / (24 * (m₀ ^ 2 + 1))) ≤ t ^ 2 / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith only [sq_nonneg t, sq_nonneg m₀]
      refine e₄.trans (le_trans (le_of_eq ?_) (e₅.trans e₆))
      change 12 * NonGaussian.Threshold.axial ν k * (m₀ * (z a).val * (m₀ * (z a).val)) = _
      ring
    linarith only [e₁, e₂]
  have hg : cost g (fun x : ↥Λ => p x.val) (fun x => q x.val) ≤ c₀ := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left hv₁ (by norm_num)
  have hg₀ : 0 ≤ cost g (fun x : ↥Λ => p x.val) (fun x => q x.val) := by
    unfold cost
    positivity
  have ho (x : Site) (hx : x ∈ sites a t m s) : |a.val * (x 0 : ℝ)| ≤ t := by
    rw [abs_mul, abs_of_pos ha]
    exact sites_near ht hx
  have hd := region_defect (Λ := Λ) (T := sites a t m s) hS hf
    (fun x c hc => hΛ (hp₁ x c hc).1)
    (fun x c hc => hΛ (hq₁ (axisReflection 0 0 x) c (by
      change load z a f (axisReflection 0 0 (axisReflection 0 0 x)) c ≠ 0
      rwa [mirror_mirror])).1)
    (fun x hx => funext fun c => by
      by_contra hc
      have := load_height hs hc
      linarith only [this, (abs_le.mp (ho x hx)).2, hδ, ht])
    (fun x hx => funext fun c => by
      by_contra hc
      linarith only [(hq₁ x c hc).2, (abs_le.mp (ho x hx)).1, hδ, ht]) ht
  refine hd.trans ?_
  have e₁ := mul_le_mul_of_nonneg_left hg ht.le
  have e₂ : 1 / t * cost g (fun x : ↥Λ => p x.val) (fun x => q x.val) *
      crossing g (observedSites Λ (sites a t m s)) (fun x => p x.val) (fun x => q x.val) ≤
        1 / t * c₀ * t ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hX
      (crossing_nonneg g _ _ _) (by positivity)
  have e₃ : 1 / t * c₀ * t ^ 2 = t * c₀ := by
    field_simp
  rw [e₃] at e₂
  refine (add_le_add e₁ e₂).trans ?_
  have := mul_pos hV ht
  linarith only [this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
