module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Mode
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Input

/-! Testing the suborders before reading an observation, and charging a failure to the prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Report Ladder


open scoped Classical

variable {K : ℕ} {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} {δ : ℝ} {act : ℕ → Record K → Prop}

/-- The original law controls the stopped law on events known at the stop. -/
theorem stopped_le_mean (h : Keeping P q pass g) (hq : Regular q μ)
    (b : Guard P q μ (g K) δ act) {X : Record K → ℝ}
    (hX : At (Schatten.clock act K) X) (h0 : ∀ ξ, 0 ≤ X ξ) :
    (b.system h hq).chance.tree.mean X ≤ 2 * P.mean q μ X := by
  let S := b.system h hq
  rw [P.mean_law,Schatten.Tree.mean,mul_sum]
  simp only [← mul_assoc]
  refine sum_at_le S.le (known_time b.known K) hX h0 fun k ξ ht => ?_
  subst k
  rw [← mul_sum,sum_law hq (S.le ξ)]
  change (∑ η ∈ block (S.time ξ) ξ, S.chance.path K η) ≤ _
  rw [S.chance.sum_path (S.le ξ),← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₁ := S.mass_eq (ξ := ξ) (k := S.time ξ) le_rfl
  rw [walk_start h hq,walk_mass h hq (S.le ξ)] at h₁
  have h₂ : P.cond q μ (S.time ξ) (g K) ξ ≤ 1 :=
    P.cond_le hq (indicator_integrable (h.indicator K) (h.measurable K))
      fun η ω => (indicator_mem (h.indicator K) η ω).2
  have h₃ := mul_le_mul_of_nonneg_right h₂ (P.mass_pos hq (S.time ξ) ξ).le
  have h₄ := mul_le_mul_of_nonneg_right b.prior
    (mul_pos (by positivity : (0:ℝ) < 2 ^ S.time ξ) (S.chance.path_pos (S.time ξ) ξ)).le
  linarith [(P.mass_pos hq (S.time ξ) ξ)]

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S : Finset Site} {L J R : ℕ} {A : ℝ} {P : Protocol ↥S K}
  {𝒯 : Test i j ν R L J A P I} {g : ℕ → Record K → SpinConfiguration N → ℝ}

/-- Check only suborders of groups intersecting this time. -/
def fixed (𝒯 : Test i j ν R L J A P I) (k : ℕ) (ξ : Record K) : Prop :=
  ∀ b, (𝒯.start b).val ≤ k → k ≤ (𝒯.stop b).val → Cap.High 𝒯 b k ξ

theorem known_fixed (𝒯 : Test i j ν R L J A P I) (k : ℕ) : Known k (fixed 𝒯 k) := by
  intro ξ η hs
  have h₁ {ξ η} (hs : Same k ξ η) (b : I) (hh : Cap.High 𝒯 b k ξ) :
      Cap.High 𝒯 b k η := by
    intro f hf E hlow e t u hu hu' B
    have h₂ : Density P (signal i j _) ν.toMeasure k ξ (𝒯.pass b) f := by
      refine ⟨hf.measurable,hf.range,?_,fun F hF hF' => ?_⟩
      · rw [P.known_cond ξ η hs]
        exact hf.mass
      rw [P.known_cond ξ η hs,P.known_cond ξ η hs]
      exact hf.below F hF hF'
    have h₃ : denseMean P (signal i j _) ν.toMeasure k ξ f = E := by
      funext F
      rw [denseMean,P.known_cond ξ η hs,P.known_cond ξ η hs]
      rfl
    specialize hh f h₂
    dsimp only at hh
    rw [h₃] at hh
    have h₄ : (fun F : SpinConfiguration N → ℝ => P.cond (signal i j _) ν.toMeasure k
        (fun ζ σ => 𝒯.pass b ζ σ * F σ) ξ) =
        (fun F : SpinConfiguration N → ℝ => P.cond (signal i j _) ν.toMeasure k (fun ζ σ => 𝒯.pass b ζ σ * F σ) η) :=
      funext fun _ => P.known_cond ξ η hs
    rw [← h₄]
    exact hh hlow e t u hu hu' B
  exact propext ⟨fun h b hl hu => h₁ hs b (h b hl hu),fun h b hl hu => h₁ hs.symm b (h b hl hu)⟩

def failure (𝒯 : Test i j ν R L J A P I) (k : ℕ) (ξ : Record K) : ℝ :=
  if fixed 𝒯 k ξ then 0 else 1

theorem failure_nonneg (𝒯 : Test i j ν R L J A P I) (k : ℕ) (ξ : Record K) :
    0 ≤ failure 𝒯 k ξ := by unfold failure; split_ifs <;> norm_num

theorem failure_moment {d e : ℝ} (hs : Cap.Static 𝒯 d e)
    (h : Keeping P (signal i j _) 𝒯.pass g) (hq : Regular (signal i j S) ν.toMeasure)
    (b : Guard P (signal i j _) ν.toMeasure (g K) δ act) :
    (b.system h hq).chance.tree.moment 1 (fun ξ => failure 𝒯 ((b.system h hq).time ξ) ξ) ≤ 2*e := by
  let X := fun ξ => failure 𝒯 (Schatten.clock act K ξ) ξ
  have hx (ξ) : 0 ≤ X ξ := failure_nonneg _ _ _
  have hX : At (Schatten.clock act K) X := by
    intro k ξ η ht h'
    have hu := at_clock b.known K k ξ η ht h'
    simp only [X,← hu,ht,failure,known_fixed 𝒯 k ξ η h']
  obtain ⟨bad,hbad,hmean,hgood⟩ := hs.high
  have hle : P.mean (signal i j _) ν.toMeasure X ≤ e := by
    refine (P.mean_le_mean (Y := bad) hq fun ξ => ?_).trans hmean
    rcases hbad ξ with hb | hb
    · have hf : fixed 𝒯 (Schatten.clock act K ξ) ξ :=
        fun b hl hu => hgood ξ hb b _ hl (hu.trans (Nat.le_succ _))
      simp only [X,failure,ite_eq_left hf,hb,le_refl]
    · simp only [X,failure,hb]
      split_ifs <;> norm_num
  change (b.system h hq).chance.tree.moment 1 X ≤ _
  simp only [Schatten.Tree.moment,abs_of_nonneg (hx _),Real.rpow_one,div_one]
  exact (stopped_le_mean h hq b hX hx).trans (mul_le_mul_of_nonneg_left hle zero_le_two)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
