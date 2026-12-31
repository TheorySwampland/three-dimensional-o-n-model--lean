module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Diagonal
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Reference
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Outer

/-! Local hypotheses for selecting the exterior window. Each primary law
may have its own strictly positive overlap. A bounded set of test levels
then suffices to start every sufficiently late row. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {F : Set X} {V : ℕ → ℕ → X}
  {J : ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℝ} {B W : ℝ}

/-- A single level works eventually on a sequence approaching one primary law.
No uniformity in the law or the sequence is requested. -/
def StartAt (D : ℕ → ℕ → ℕ → ℝ) (V : ℕ → ℕ → X) (F : Set X) (B : ℝ) : Prop :=
  ∀ i t : ℕ → ℕ, Tendsto i atTop atTop → Tendsto t atTop atTop →
    ∀ P ∈ F, Tendsto (fun a => V (i a) (t a)) atTop (𝓝 P) →
    ∀ M : ℝ, ∃ h : ℕ, ∃ᶠ a in atTop, M ≤ B^h * D (i a) (t a) (t a+1+h)

theorem StartAt.bounded (hl : StartAt D V F B) (hv : Approaches V J F) (M : ℝ) :
    ∃ H N : ℕ, ∀ i ≥ N, ∀ t ≥ N, t ≤ J i →
      ∃ h ≤ H, M ≤ B^h * D i t (t+1+h) := by
  by_contra! he
  choose i hi t ht hj hm using fun a => he a a
  have hi' := tendsto_atTop_mono hi tendsto_id
  have ht' := tendsto_atTop_mono ht tendsto_id
  obtain ⟨P,hP,v,hv',htend⟩ := hv i t hi' ht' (Eventually.of_forall hj)
  have hs := hv'.tendsto_atTop
  obtain ⟨h,hh⟩ := hl (i ∘ v) (t ∘ v) (hi'.comp hs) (ht'.comp hs) P hP htend M
  obtain ⟨a,ha,ha'⟩ := (hh.and_eventually (hs.eventually_ge_atTop h)).exists
  exact (hm (v a) h ha').not_ge ha

/-- Both directions of the norm ratio after extraction at a primary law.
Only an unbounded separation between the observation and window is needed. -/
def RatiosAt (D : ℕ → ℕ → ℕ → ℝ) (V : ℕ → ℕ → X) (F : Set X) (B : ℝ) : Prop :=
  ∀ i t k : ℕ → ℕ, Tendsto i atTop atTop → Tendsto (fun a => k a - t a) atTop atTop →
    ∀ c C : ℝ, 0 < c → 0 < C → (∀ᶠ a in atTop, t a + 1 ≤ k a ∧
      History (D (i a) (t a)) (t a+1) (k a) B c C) →
    ∀ P ∈ F, Tendsto (fun a => V (i a) (k a)) atTop (𝓝 P) →
    ∃ (v : ℕ → ℕ) (b : ℝ), StrictMono v ∧ 0 < b ∧ b < B ∧
      Ratios (fun a => D (i (v a)) (t (v a))) (k ∘ v) b

theorem RatiosAt.law (hr : RatiosAt D V F B) (hv : Approaches V J F) : RatioLaw D J B := by
  intro i t k hi ht c C hc hC hh
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun _ => Nat.sub_le ..) ht
  obtain ⟨P,hP,v,hv',htend⟩ := hv i k hi hk (hh.mono fun _ h => h.2.1)
  have hs := hv'.tendsto_atTop
  obtain ⟨w,b,hw,hb,hb',h⟩ :=
    hr (i ∘ v) (t ∘ v) (k ∘ v) (hi.comp hs) (ht.comp hs) c C hc hC
      (by filter_upwards [hs.eventually hh] with a ha; exact ⟨ha.1,ha.2.2⟩) P hP htend
  exact ⟨v ∘ w,b,hv'.comp hw,hb,hb',h⟩

/-- The first fixed test can be chosen separately for each law.
Monotonicity gives the same starting bound for all earlier levels. -/
theorem reference_at (hB : 1 < B) (hw : ∀ i t, D i t 0 ≤ W) (ha : ∀ i t, Antitone (D i t))
    (hJ : Tendsto J atTop atTop) (hv : Approaches V J F)
    (hl : StartAt D V F B) (hr : RatiosAt D V F B) :
    ∃ c C : ℝ, ∀ᶠ t in atTop, Reference (fun i => D i t) J (t+1) B c C := by
  obtain ⟨M,hM,hstep⟩ := advance hB
    (fun i t k => (ha i t (Nat.zero_le k)).trans (hw i t)) (hr.law hv)
  obtain ⟨H,N,hN⟩ := hl.bounded hv M
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hb := zero_lt_one.trans hB
  refine ⟨M/B^H,B^H,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N] with t ht ht'
  refine ⟨hB,div_pos hp (pow_pos hb _),pow_pos hb _,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N,hJ.eventually_ge_atTop t]
    with i hi hi' hj k hk hk'
  obtain ⟨h,hH,hstart⟩ := hN i hi' t ht' hj
  have hv' := reference_row hB hp (ha i t) hstart (hstep i hi t ht) k hk hk'
  have hpow := pow_le_pow_right₀ hB.le hH
  have hpos := pos_of_mul_pos_right ((div_pos hp (pow_pos hb h)).trans_le hv'.start)
    (pow_nonneg hb.le _)
  refine ⟨(div_le_div_of_nonneg_left hp.le (pow_pos hb _) hpow).trans hv'.start,
    fun l hl' hl'' => (hv'.compare _ hl' hl'').trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg hb.le _)) hpos.le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
