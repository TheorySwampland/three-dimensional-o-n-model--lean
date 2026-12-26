module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Interval

/-! A single screening test. The same indicator is used at every suborder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report

variable {N : ℕ+} {S : Finset Site} {K m L J R r : ℕ} {A D : ℝ} {P : Protocol ↥S K}
  {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {step : ↥S × Fin m ≃ Fin K}

/-- A test only uses reports in the past of its right endpoint and spins up to the mirror. -/
structure Trial (N : ℕ+) {K : ℕ} (v : Interval K) where
  pass : Record K → SpinConfiguration N → ℝ
  indicator : ∀ ξ σ, pass ξ σ = 0 ∨ pass ξ σ = 1
  measurable : ∀ ξ, Measurable[past N v.1] (pass ξ)
  known : ∀ σ, Known (v.2.2.val + 1) fun ξ => pass ξ σ

/-- The static bound for a fixed density and a fixed conditional functional. -/
def Power {Ω : Type} (A : ℝ) (L R r : ℕ) (p : ℤ) (Q : ↥S → Ω → ℝ)
    (E F : (Ω → ℝ) → ℝ) : Prop :=
  ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r),
    Schatten.norm (7/2) (gram F (Cap.table A L R p Q E
      (Cap.slots A R p e (band S t u R)) B)) ^ (1/2 : ℝ) ≤
        (r:ℝ) ^ (0.37 * (r:ℝ)) * Cap.factor e (u ^ (1/50 : ℝ)) B

/-- Local high order estimate on the interval, with its bad records. -/
def Large (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Protocol ↥S K) (A : ℝ) (L R r : ℕ) {v : Interval K}
    (T : Trial N v) (bad : Record K → ℝ) : Prop :=
  let q := signal i j S
  let Q := scaled i j ν R S
  ∀ ξ, bad ξ = 0 → ∀ l : ℕ, v.2.1.val ≤ l → l ≤ v.2.2.val + 1 →
    ∀ h, Density P q ν.toMeasure l ξ T.pass h →
      let E := denseMean P q ν.toMeasure l ξ h
      LowSmall E Q v.1 R r A →
        Power A L R r v.1 Q E (fun F => P.cond q ν.toMeasure l (fun η σ => T.pass η σ * F σ) ξ)

/-- Low moments at the endpoint. Here the kept event can use later reports. -/
def Small (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Protocol ↥S K) (A : ℝ) (R r : ℕ) (v : Interval K) (d : ℝ) : Prop :=
  let q := signal i j S
  let Q := scaled i j ν R S
  ∀ G : Record K → SpinConfiguration N → ℝ, (∀ ξ, Measurable (G ξ)) →
    (∀ ξ σ, G ξ σ = 0 ∨ G ξ σ = 1) →
      ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r), #B ≤ 3 →
        P.norm q ν.toMeasure 2000 (fun ξ => Tensor.square
          (Cap.low P q ν.toMeasure G Q (Cap.slots A R v.1 e (band S t u R)) B (v.2.2.val+1) ξ)) ≤
            (r:ℝ) ^ d * Cap.factor e (u ^ (1/25 : ℝ)) B

/-- A deterministic family of intervals, before selecting the tests. -/
structure Schedule (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (A D : ℝ)
    (L J R : ℕ) (I : Type) [Fintype I] where
  order : I → ℕ
  seg : I → Interval K
  range : ∀ b, L ≤ order b ∧ order b ≤ J
  valid : ∀ b, Valid P step A D R (order b) (seg b)
  count : ∀ r, L ≤ r → r ≤ J → (#{b | order b = r} : ℝ) ≤ (r:ℝ)^(A+2+D)
  cover : ∀ r, L ≤ r → r ≤ J → ∀ (l : Fin K) (x : Fin r → ↥S),
    (∀ e, ((P.site l).val 0 : ℝ) + gap A R r / 2 ≤ (x e).val 0) →
      ∃ b, order b = r ∧ (seg b).2.1 ≤ l ∧ l ≤ (seg b).2.2 ∧ Group A R (seg b).1 x

variable {I : Type} [Fintype I]

def Schedule.test (X : Schedule P step A D L J R I) (i j : Fin N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (T : ∀ b, Trial N (X.seg b)) :
    Test i j ν R L J A P I where
  order := X.order
  start b := (X.seg b).2.1
  stop b := (X.seg b).2.2
  mirror b := (X.seg b).1
  pass b := (T b).pass
  range := X.range
  segment b := (X.valid b).le
  behind b := (X.valid b).behind
  indicator b := (T b).indicator
  measurable b := (T b).measurable
  known b := (T b).known

theorem Schedule.sum_le (X : Schedule P step A D L J R I) {f : I → ℝ} {cost : ℕ → ℝ}
    (hf : ∀ b, f b ≤ cost (X.order b)) (hc : ∀ r, 0 ≤ cost r) :
    ∑ b, f b ≤ ∑ r ∈ Icc L J, (r:ℝ)^(A+2+D) * cost r := by
  rw [← sum_fiberwise_of_maps_to (t := Icc L J) (g := X.order) (fun b _ => mem_Icc.mpr (X.range b))]
  refine sum_le_sum fun r hr => ?_
  refine (sum_le_card_nsmul _ _ (cost r) fun b hb =>
    (hf b).trans_eq (congrArg cost (mem_filter.mp hb).2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (X.count r (mem_Icc.mp hr).1 (mem_Icc.mp hr).2) (hc r)

theorem schedule {s w : ℝ} {P : Protocol ↥(slab s w R) K}
    {step : ↥(slab s w R) × Fin m ≃ Fin K} {Ω : Type} [MeasurableSpace Ω]
    {q : ↥(slab s w R) → Ω → ℝ} {μ : Measure Ω} {Y τ γ c C : ℝ}
    (h : Faces P q μ step R Y τ γ c C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 < R)
    (hL : 288 ≤ L) (J : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Schedule P step A D L J R I) := by
  let M := fun r => intervals P step A D R r
  let U := Σ r : ↥(Icc L J), ↥(M r)
  refine ⟨U,inferInstance,⟨fun b => b.1.val,fun b => b.2.val,fun b => mem_Icc.mp b.1.property,
    fun b => valid_interval h b.2.property,?_,?_⟩⟩
  · intro r hr _
    have hr' : 1 ≤ r := by omega
    have he : #{b : U | b.1.val = r} ≤ #(M r) := by
      refine card_le_card_of_injOn (fun b => b.2.val) (fun b hb => ?_) ?_
      · have hbr := (mem_filter.mp hb).2
        exact hbr ▸ b.2.property
      · rintro ⟨a,x⟩ h₁ ⟨a',x'⟩ h₂ he
        have haa : a = a' := Subtype.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
        subst a'
        exact congrArg (Sigma.mk a) (Subtype.ext he)
    refine (Nat.cast_le.mpr he).trans ((interval_count P step R hA hD hr').trans ?_)
    have hr₂ : (288:ℝ) ≤ r := by exact_mod_cast hL.trans hr
    refine (mul_le_mul_of_nonneg_right hr₂ (by positivity : 0 ≤ (r:ℝ)^(A+1+D))).trans_eq ?_
    rw [show A+2+D = A+1+D+1 by ring,Real.rpow_add_one (Nat.cast_pos.mpr hr').ne',mul_comm]
  · intro r hr hr' l x hx
    obtain ⟨v,hv,h₁,h₂,hg⟩ := interval_cover h hA hR D (by omega) l x hx
    exact ⟨⟨⟨r,mem_Icc.mpr ⟨hr,hr'⟩⟩,⟨v,hv⟩⟩,rfl,h₁,h₂,hg⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
