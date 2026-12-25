module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Tower

/-! The data of the merging for the amplitudes satisfy the hypotheses of the merging theorem,
with the inputs (P2), (P3) and (P4) of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ι : Type} [DecidableEq ι] {P : Param} {i j : Fin N}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The inputs on the state: the comparison with the envelope, the growth of the moments, and the
sums of the covariances in the layers. -/
structure Input (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C₁ C : ℝ)
    (P : Param) : Prop where
  growth_nonneg : 0 ≤ C₁
  spread_nonneg : 0 ≤ C
  compare : Compare i j ν
  growth : Growth i j ν C₁
  spread : ∀ r, 1 ≤ r → r ≤ P.J → Spread i j ν C (P.M ^ r) (P.size r)
  norm : 4 * C₁ ^ 2 * (512 * (P.K:ℝ) ^ 12 * C) ≤ P.Λ ^ 2

theorem Param.Fits.deep (hP : P.Fits) (l : ℕ) :
    ((1:ℝ) + (⌊P.cut l / (6 * P.d)⌋₊ - 1 : ℕ)) * (2 * P.d : ℕ) * 3 ≤ P.cut l := by
  have hd : (0:ℝ) < P.d := by exact_mod_cast hP.d
  have h1 : (24:ℝ) * P.d ≤ P.M := by exact_mod_cast hP.label
  have h2 := hP.cut_ge l
  have h3 : 1 ≤ ⌊P.cut l / (6 * P.d)⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have h4 : (⌊P.cut l / (6 * P.d)⌋₊ : ℝ) ≤ P.cut l / (6 * P.d) := Nat.floor_le (by
    have := hP.M_pos.le.trans h2; positivity)
  rw [le_div_iff₀ (by positivity)] at h4
  rw [Nat.cast_sub h3]
  push_cast
  linarith

/-- The separated estimate for a block of labels, in a layer in which one label is free. -/
theorem separate_block (hr : IsReflectionPositiveState ν.toMeasure) (hP : P.Fits) {x : ι → Site}
    {E : Set Site} {l r : ℕ} (hr1 : 1 ≤ r) (hrl : r ≤ l) {C : Finset (Option ι)} {k : ι}
    (hf : Apart x E (P.gap l) C k) {C' : Finset (Option ι)} (hC : C' ⊆ C.erase (some k))
    {F : SpinConfiguration N → ℝ} {A : ℝ}
    (hF : Measurable[sites (ball (x k) (3 * P.d * P.M ^ l))] F) (hA : ∀ σ, |F σ| ≤ A)
    {G : Option ι → SpinConfiguration N → ℝ} {B : Option ι → ℝ}
    (hG : ∀ q ∈ C', Measurable[sites (q.elim E fun q => ball (x q) (3 * P.d * P.M ^ l))] (G q))
    (hB : ∀ q ∈ C', 0 ≤ B q ∧ ∀ σ, |G q σ| ≤ B q) :
    |∫ σ, (F σ - avg move (kernel P.K P.M r) F σ) * ∏ q ∈ C', G q σ ∂ν.toMeasure| ≤
      P.gain l * (A * ∏ q ∈ C', B q) := by
  obtain ⟨n, hn, h1, h2⟩ := hf
  have hM := hP.M_pos
  have hM1 : (1:ℝ) ≤ P.M := by exact_mod_cast (by have := hP.three; omega : 1 ≤ P.M)
  have hpow := hP.power l
  have hg0 : (P.M:ℝ) ^ 10 * P.M ^ l ≤ P.gap l := le_mul_of_one_le_right (by positivity) hpow
  have h3 : (24:ℝ) * P.d ≤ P.M := by exact_mod_cast hP.label
  have hd : (1:ℝ) ≤ P.d := by exact_mod_cast hP.d
  have hl1 : (1:ℝ) ≤ (P.M:ℝ) ^ l := one_le_pow₀ hM1
  have h10 : (P.M:ℝ) ≤ P.M ^ 10 := le_self_pow₀ hM1 (by norm_num)
  have hg1 : 24 * P.d * (P.M:ℝ) ^ l ≤ P.gap l :=
    (mul_le_mul_of_nonneg_right (h3.trans h10) (by positivity)).trans hg0
  have hg24 : 24 ≤ P.gap l := by nlinarith
  set g := ⌊P.gap l / 2⌋₊ with hgdef
  have hgle : (g:ℝ) ≤ P.gap l / 2 := Nat.floor_le (by linarith)
  have hgge : P.gap l / 4 ≤ g := by
    have := Nat.lt_floor_add_one (P.gap l / 2)
    linarith
  have hgpos : 0 < g := by
    have : (0:ℝ) < g := by linarith
    exact_mod_cast this
  have room (a b : ℤ) (h : (b:ℝ) + P.gap l ≤ a) :
      b + 2 * (2 * (3 * P.d * P.M ^ l : ℕ)) + g ≤ a := by
    have : (b:ℝ) + 2 * (2 * (3 * P.d * P.M ^ l : ℕ)) + g ≤ a := by push_cast; nlinarith
    exact_mod_cast this
  have hside (q) (hq : q ∈ C') :
      (∀ y ∈ q.elim E fun q => ball (x q) (3 * P.d * P.M ^ l),
        n.ht y ≤ n.ht (x k) - 2 * (3 * P.d * P.M ^ l : ℕ) - g) ∨
      ∀ y ∈ q.elim E fun q => ball (x q) (3 * P.d * P.M ^ l),
        n.ht (x k) + 2 * (3 * P.d * P.M ^ l : ℕ) + g ≤ n.ht y := by
    obtain ⟨hne, hqC⟩ := mem_erase.1 (hC hq)
    cases q with
    | none =>
      refine (h2 hqC).imp (fun h y hy => ?_) fun h y hy => ?_
      · have := room _ _ (h y hy); omega
      · have := room _ _ (h y hy); omega
    | some q =>
      have h := h1 q (fun e => hne (by rw [e])) hqC
      rcases le_abs.1 h with h | h
      · left
        intro y hy
        have h5 := (ht_ball n hy).2
        have := room (n.ht (x k)) (n.ht (x q)) (by push_cast at h; linarith)
        omega
      · right
        intro y hy
        have h5 := (ht_ball n hy).1
        have := room (n.ht (x q)) (n.ht (x k)) (by push_cast at h; linarith)
        omega
  have hs := separate_sides hr (hn.steep hr) (kernel_spec hP.K hP.order hr1)
    (by have := hP.K; omega) hgpos hF hA hG (fun q hq => (hB q hq).2) hside
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have h4 : 0 < Source.gain := by norm_num [Source.gain]
    have hgr : (0:ℝ) < g := by exact_mod_cast hgpos
    unfold Param.gain
    refine mul_le_mul (by linarith [hP.norm]) (pow_le_pow_left₀ (by positivity) ?_ _)
      (by positivity) (by linarith [hP.one])
    rw [div_le_div_iff₀ hgr (by positivity)]
    have h5 : ((P.M ^ r : ℕ) : ℝ) ≤ P.M ^ l := by
      push_cast; exact pow_le_pow_right₀ hM1 hrl
    calc Source.gain * ((P.M ^ r : ℕ) : ℝ) * (P.M ^ 10 * P.ratio l ^ P.ε) ≤
          Source.gain * P.M ^ l * (P.M ^ 10 * P.ratio l ^ P.ε) := by gcongr
      _ = 4 * Source.gain * (P.gap l / 4) := by unfold Param.gap; ring
      _ ≤ 4 * Source.gain * g := by gcongr
  · obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
    exact mul_nonneg ((abs_nonneg _).trans (hA σ)) (prod_nonneg fun q hq => (hB q hq).1)

/-- The hypotheses of the merging theorem. -/
theorem tower_good (hr : IsReflectionPositiveState ν.toMeasure) (hP : P.Fits) {C₁ C : ℝ}
    (I : Input i j ν C₁ C P) (h : ∀ z, MeasurePreserving (move z) ν.toMeasure ν.toMeasure)
    (x : ι → Site) {E : Set Site} {Z : SpinConfiguration N → ℝ} (hZ : Tame Z)
    (hZ2 : ∫ σ, Z σ ^ 2 ∂ν.toMeasure ≤ 1) (hZE : Measurable[sites E] Z) :
    (tower P i j ν h x E Z).Good where
  extra_tame := hZ
  extra_square := hZ2
  extra_le := sites_le E
  extra_field := hZE
  label := hP.d
  norm := hP.one
  near l := by simp [tower, frame]
  radius l := by
    change 3 * P.M ^ l ≤ P.M ^ (l + 1)
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hP.three
  kernel l z hz c := by
    change z ∈ (kernel P.K P.M l).support at hz
    change |z c| ≤ ((P.M ^ l : ℕ) : ℤ)
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [kernel_zero, Finsupp.support_single _ one_ne_zero, mem_singleton] at hz
      simp [hz]
    · exact (kernel_spec hP.K hP.order hl).support z hz c
  bound l := by
    change ∑ z ∈ (kernel P.K P.M l).support, |kernel P.K P.M l z| ≤ P.Λ
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [kernel_zero, Finsupp.support_single _ one_ne_zero, sum_singleton]
      simpa using hP.one
    · exact (kernel_spec hP.K hP.order hl).mass.trans hP.norm
  size_pos := hP.size_pos
  size_anti := hP.size_anti
  moment l hl hJ a F _ hF h0 := average_moment I.compare I.growth (I.spread l hl hJ) h
    (Nat.one_le_pow _ _ (by have := hP.three; omega)) (kernel_spec hP.K hP.order hl)
    I.growth_nonneg I.spread_nonneg (hP.size_pos l).le (zero_le_one.trans hP.one) I.norm hF h0
  cut l := (by exact_mod_cast (by have := hP.three; omega : 1 ≤ P.M) : (1:ℝ) ≤ P.M).trans
    (hP.cut_ge l)
  deep := hP.deep
  gain_pos := hP.gain_pos
  gain_le := hP.gain_le
  separate l r hr1 hrl _ C k _ hf C' hC F A hF hA G B hG := by
    refine separate_block hr hP hr1 hrl hf hC hF hA (fun q hq => ?_) fun q hq => (hG q hq).2
    have := (hG q hq).1
    cases q <;> exact this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
