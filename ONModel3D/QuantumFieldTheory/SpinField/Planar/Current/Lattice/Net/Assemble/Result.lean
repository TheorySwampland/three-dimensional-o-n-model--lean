module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Result

/-!
# The symmetric approximation of an exponential

For a fixed width of the layer the independent layers give an even function of
separated cubes. It is replaced by a function of finitely many readings with a
bounded number of choices. One choice occurs for infinitely many spacings, and
the limit along them is the approximation on the field.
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
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Displacement (Report.SingleBox)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net
open Current.Lattice.Unique (Approximant Arranged regionSpace blocks Within)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing} {r : ℝ}

/-- One of finitely many choices occurs infinitely often. -/
theorem frequent_choice {ι : Type*} [Finite ι] {P : ℕ → ι → Prop} (h : ∀ᶠ k in atTop, ∃ j, P k j) :
    ∃ j, ∃ᶠ k in atTop, P k j := by
  by_contra hn
  simp only [not_exists, not_frequently] at hn
  obtain ⟨k, ⟨j, hj⟩, hk⟩ := (h.and (eventually_all.mpr hn)).exists
  exact hk j hj

theorem half_large (ha : Vanishing a) (hr : 0 < r) : Tendsto (fun k => half r (a k)) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  have h : ∀ᶠ k in atTop, (a k).val < r / (n + 1) :=
    (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha).eventually_lt_const (by positivity)
  filter_upwards [h] with k hk
  have h₀ : 0 < (a k).val := (a k).property
  have h₁ := half_low (a k) r
  rw [lt_div_iff₀ (by positivity)] at hk
  have h₂ : (a k).val * n ≤ (a k).val * half r (a k) := by linarith only [h₁, hk, h₀]
  exact_mod_cast le_of_mul_le_mul_left h₂ h₀

/-- An empty arrangement may be replaced by one cube at the origin. -/
theorem fill_cube {t : ℝ} {m : ℕ} {c : Fin m → Point 2} {e : Equiv.Perm (Fin m)} (ht : 5 * r ≤ t)
    (hin : ∀ i, |c i 0| + 5 * r ≤ t) (hsep : ∀ i j, i ≠ j → 10 * r ≤ ‖c i - c j‖)
    (hc : ∀ i, c (e i) = flip 0 (c i)) :
    ∃ (n : ℕ) (d : Fin n → Point 2) (g : Equiv.Perm (Fin n)), 0 < n ∧
      (∀ i, |d i 0| + 5 * r ≤ t) ∧ (∀ i j, i ≠ j → 10 * r ≤ ‖d i - d j‖) ∧
      (∀ i, d (g i) = flip 0 (d i)) ∧ ∀ i, ∃ j, d j = c i := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst m
    refine ⟨1, fun _ => 0, Equiv.refl _, one_pos, fun _ => by simpa using ht,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => ?_, fun i => i.elim0⟩
    funext k
    by_cases hk : k = 0
    · subst k
      simp [Unique.flip]
    · simp [Unique.flip, hk]
  · exact ⟨m, c, e, h, hin, hsep, hc, fun i => ⟨i, rfl⟩⟩

/-- An exponential of a source in front of the plane has symmetric
approximations on sparse cubes, for every small width of the layer. -/
theorem exists_approximant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (f : SpinTest 2) (hf : HasCompactSupport ⇑f)
    (hp : tsupport ⇑f ⊆ {y | 0 < y 0}) (F : Space μ)
    (hF : ⇑F =ᵐ[μ.toMeasure] fun ω => Real.exp (ω f)) :
    ∃ N t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
      ∃ (m : ℕ) (c : Fin m → Point 2) (r : ℝ) (e : Equiv.Perm (Fin m)) (G : Space μ),
        Approximant (Window.regular hν hS h) h.reconstruction F t N r c e G := by
  obtain ⟨C, t₀, hC, ht₀, hlayer⟩ := Layer.layers hν hS h f hf hp
  let B := C + √(√C) + 3
  have hB : 0 ≤ B := by positivity
  refine ⟨B, min t₀ 1, lt_min ht₀ one_pos, fun t ht htt => ?_⟩
  obtain ⟨r, m₀, c₀, e₀, a, Q, hr, hthin, hsize, hin₀, hsep₀, hc₀, ha, hQ⟩ :=
    hlayer t ht (htt.trans_le (min_le_left _ _))
  obtain ⟨m, c, e, hm₀, hin, hsep, hc, hcover⟩ := fill_cube hthin hin₀ hsep₀ hc₀
  have hs₀ : 0 < √t := Real.sqrt_pos.mpr ht
  have hs₁ : √t ≤ 1 := Real.sqrt_le_one.mpr (htt.le.trans (min_le_right _ _))
  have hqC : 0 < √C := Real.sqrt_pos.mpr hC
  let l := √C / √t
  have hl : 0 < l := div_pos hqC hs₀
  have hCl : √C / l = √t := by
    simp only [l]
    field_simp
  let ε := √t / l
  have hε : 0 < ε := div_pos hs₀ hl
  obtain ⟨N, hN⟩ := exists_outer hν hw hm₀ hε
  let d := √t / (l * (N * m + 1))
  have hd : 0 < d := by positivity
  have hld : l * (ε + N * (m * d)) ≤ 2 * √t := by
    have h₁ : l * ε = √t := mul_div_cancel₀ _ hl.ne'
    have h₂ : l * (N * (m * d)) = √t * (N * m / (N * m + 1)) := by
      simp only [d]
      field_simp
    have h₃ : (N * m / (N * m + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [mul_add, h₁, h₂]
    linarith only [mul_le_mul_of_nonneg_left h₃ hs₀.le]
  choose L b q hin' hq hmag using fun i => exists_magnets hν hS h hs ha (c i) hr hd
  have hsmall : ∀ᶠ k in atTop, 19 * (a k).val ≤ r := by
    have h₁ : ∀ᶠ k in atTop, (a k).val < r / 19 :=
      (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha).eventually_lt_const (by positivity)
    filter_upwards [h₁] with k hk
    linarith only [hk]
  let E (J : Fin N → ∀ i, Fin (L i)) (k : ℕ) : Observable := fun σ =>
    symmetric b q J l fun x => sampled z S (a k) σ ((big b).tests x)
  have hgood : ∀ᶠ k in atTop, ∃ J : Fin N → ∀ i, Fin (L i),
      (∀ Z : Observable, IsBoundedObservable Z →
        DependsOn Z {x | position (a k) x ∈ Unique.beyond r t c} →
          |∫ σ, Z σ * (Real.exp (sampled z S (a k) σ f) - E J k σ) ∂ν.toMeasure| ≤
            (C * √t + √C / l + l * (ε + N * (m * d))) * √(∫ σ, Z σ ^ 2 ∂ν.toMeasure)) ∧
      √(∫ σ, E J k σ ^ 2 ∂ν.toMeasure) ≤ √(√C) + l * (ε + N * (m * d)) := by
    filter_upwards [hQ, hsmall, (half_large ha hr).eventually hN, eventually_all.mpr hmag]
      with k hk hak hO hM
    obtain ⟨hQb, hQd, hQe, hQ₄, hQt⟩ := hk
    have ha₀ : 0 < (a k).val := (a k).property
    have hQd' : DependsOn (Q k) {x | ∃ i, ‖position (a k) x - c i‖ ≤ r} := by
      refine hQd.mono ?_
      rintro x ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hcover i
      exact ⟨j, by rwa [hj]⟩
    exact exists_choice hν hS (fun i j => (hq i j).1) (fun i j => (hq i j).2) hak hsep hc hl hC.le
      hd.le hQb hQd' hQe hQ₄ hQt hO fun i X hX hx hX' => hM i (half r (a k))
        (by linarith only [half_low (a k) r, ha₀])
        (by linarith only [half_high (a k) hr.le, ha₀]) X hX hx hX'
  obtain ⟨J, hJ⟩ := frequent_choice hgood
  have hqc : ∀ i j, Continuous (q i j) := fun i j => (hq i j).1
  have hqb : ∀ i j x, |q i j x| ≤ 1 := fun i j => (hq i j).2
  let hm := Window.regular hν hS h
  let G : Space μ := (symmetric_memLp J l μ hqc hl.le hqb).toLp
  have hG : ⇑G =ᵐ[μ.toMeasure] fun ω => symmetric b q J l fun x => ω ((big b).tests x) :=
    MemLp.coeFn_toLp _
  have hcont := symmetric_continuous J l hqc
  have hbound := symmetric_bound J l hl.le hqb
  have he : C * √t + √C / l + l * (ε + N * (m * d)) ≤ B * √t := by
    rw [hCl]
    have h₁ : 0 ≤ √(√C) * √t := by positivity
    simp only [B]
    linarith only [hld, h₁]
  refine ⟨m, c, r, e, G, ⟨hr, hin, hsep⟩, hthin, hc, ?_, ?_, ?_, ?_, ?_⟩
  · refine hsize.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr.le)
      (by positivity))
    have h₁ := Real.sqrt_nonneg √C
    simp only [B]
    linarith only [h₁]
  · exact Unique.table_mem hm (big_within hc hin') hcont.measurable
      (symmetric_memLp J l μ hqc hl.le hqb)
  · exact symmetric_even J l hm h.reconstruction hG
  · refine limit_norm hS h ha hcont hbound hB hG (hJ.mono fun k hk => ?_)
    refine (Real.sqrt_le_left hB).mp (hk.2.trans ?_)
    simp only [B]
    linarith only [hld, hs₁, hC]
  · intro Z hZ
    have hn := limit_near hν hS h ha hm.products hf hcont hbound hF hG (U := Unique.beyond r t c)
      (hJ.mono fun k hk => hk.1) Z hZ
    refine hn.trans ((mul_le_mul_of_nonneg_right he (norm_nonneg Z)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
