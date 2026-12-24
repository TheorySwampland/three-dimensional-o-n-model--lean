module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Cutoff
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Setting
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Short
public import ONModel3D.StatisticalMechanics.Stiffness.Assembly.Stabilizer
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Result
import Mathlib.Tactic.Linarith

/-! The upper bound of the response in a plane which contains a unit axis orthogonal
to the magnetization, continuity/stiffness.md, section 3, for any number of
components. The pairing of the balanced potential with a rough prediction of the
current is small over the whole lattice, and near the source it converges to a
multiple of the boundary functional. So the functional of the residual current
vanishes, and the response is the squared mean in the plane divided by the
amplitude. The balanced potential is the only input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (IsAligned)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Within)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β A ρ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {e X Y : Spin N}

/-- The balanced potentials of all sources exist for all pairs of colours with the
same positive mean. -/
def Balances (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ E : Axes N, IsAligned E ν → ∀ L : ℕ, 1 ≤ L →
    ∃ (n : ℕ) (c d₀ : ℝ), 1 ≤ n ∧ Strip.HasBalance β E ν n c d₀ L

/-- A quantity below all these errors vanishes. -/
theorem eq_zero_of_small {a : ℝ} (h : ∀ θ : ℝ, 0 < θ → |a| ≤ 5 * θ) : a = 0 := by
  by_contra hn
  have h1 := abs_pos.mpr hn
  linarith [h (|a| / 6) (by positivity)]

/-- The response of the plane times the amplitude is the squared mean in the plane. -/
theorem plane_response_eq (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hm : 0 < spontaneousMagnetization N β)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) (hb : Balances β ν)
    (hXY : ⟪X.val, Y.val⟫_ℝ = 0) (hY : ⟪Y.val, e.val⟫_ℝ = 0) (hX : 0 < ⟪X.val, e.val⟫_ℝ)
    (hρ : HasResponse β ν (planeRotation X Y) (planeRotation X Y) ρ) (hA : HasSpinAmplitude ν e A) :
    ρ * A = ⟪X.val, magnetization ν⟫_ℝ ^ 2 := by
  let E := frame X Y hXY
  have hE : IsFrame E X Y := isFrame_frame hXY
  have hYm : ⟪Y.val, magnetization ν⟫_ℝ = 0 := by rw [he, real_inner_smul_right, hY, mul_zero]
  have hXm : 0 < ⟪X.val, magnetization ν⟫_ℝ := by rw [he, real_inner_smul_right]; positivity
  have ha : IsAligned E ν := isAligned_frame hE hYm hXm
  have hA0 : 0 < A := Joint.amplitude_pos hN hβ hν hm he hA
  let κ := ρ - ⟪X.val, magnetization ν⟫_ℝ ^ 2 / A
  suffices hκ : κ = 0 by
    have h1 : ρ = ⟪X.val, magnetization ν⟫_ℝ ^ 2 / A := sub_eq_zero.mp hκ
    rw [h1, div_mul_cancel₀ _ hA0.ne']
  obtain ⟨u, ℓ₀, hu, ⟨d, hd, hl⟩, ⟨b, hbc, hne⟩, hT, hr, ho⟩ :=
    Orbit.exists_flow_nonzero (E := E) hN hβ hν hm he hY hρ hA hE
  let ℓ : RealTest →ₗ[ℝ] ℝ := κ • ℓ₀
  have hTℓ : IsTrace ℓ := fun M => by
    obtain ⟨C, hC⟩ := hT M
    refine ⟨|κ| * C, fun f B hf hB => ?_⟩
    change |κ * ℓ₀ f| ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC f B hf hB) (abs_nonneg κ)
  let F := flow β ν X Y A u
  have hmom := exists_flow_moment (X := X) (u := u) hN hβ hν hm he hY hA hρ hu
  obtain ⟨K, w, C, D, V, hc, hmix, hFc, hFl⟩ := exists_cuts (ℓ := ℓ) hβ hν ha hE
    (isWindow_flow (X := X) (Y := Y) (A := A) hβ hν hu hd hl) hr (hmom 4)
  obtain ⟨s, g, L, hs, hL, hgL, hgc, hg, hg0, hgb⟩ := exists_source hbc
  obtain ⟨n, c, d₀, hn, hbal⟩ := hb E ha L hL
  have hdis := Cut.disintegrates hβ hν ha
  have hsign := Cut.signDecay hβ hν ha
  obtain ⟨t₀, ht₀, hpot⟩ := Walk.exists_potentialBounds hβ hν ha
  have hmo := (hpot t₀ ht₀ le_rfl).2.moments
  have hen := (hpot t₀ ht₀ le_rfl).2.energy
  have hlow := Compact.lowerTail hβ hν ha
  obtain ⟨t₁, ht₁, hrep⟩ := Compact.exists_represents hβ hν ha
  have hrank := Compact.finiteRank hβ hmo hen hlow (hrep t₁ ht₁ le_rfl)
  have herg := Compact.ergodicReplacement hβ hν ha hmo hen hlow
  have hmean := Compact.meanLimit hβ hν ha hmo hen hlow he hA
  obtain ⟨C₃, hC₃, hsrc⟩ := hc.source_le hβ hν hE hYm hdis hsign hmix hFc hFl (hmom 2) ho hg hgL hgc
    (exists_window_moment hN hβ hν hm he hY hA g)
  obtain ⟨C₄, δ, l₀, hC₄, hδ, hl₀, hglob⟩ := hc.global_le hβ.le hν.stationary hν.gibbs hdis hbal
    (fun R x => Strip.measurable_balancedShort hβ.le E hn c d₀ L R _ x) hmix hFc hFl (hmom 6) hg hgL
      hg0 hsrc
  let b' : RealTest := s • b
  have hb'c : HasCompactSupport (⇑b') := HasCompactSupport.intro hbc fun x hx => by
    change s * b x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨m₁, hm₁, hbm⟩ := exists_within hb'c
  let q := A / ⟪E.p, magnetization ν⟫_ℝ
  have hq : q ≠ 0 := (div_pos hA0 ha.positive).ne'
  have hzero : q * ℓ b' = 0 := by
    refine eq_zero_of_small fun θ hθ => ?_
    have hr1 : ∀ᶠ m : ℕ in atTop, C₄ * (m:ℝ) ^ (-δ) ≤ θ := by
      have h1 := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C₄
      rw [mul_zero] at h1
      exact h1.eventually (ge_mem_nhds hθ)
    obtain ⟨m, hm1, hm2, hm3⟩ := (hr1.and ((eventually_ge_atTop m₁).and
      (eventually_ge_atTop ⌈l₀⌉₊))).exists
    obtain ⟨χ, hχ⟩ := exists_cutoff m (hm₁.trans hm2)
    have hχb : testMul χ b' = b' := by
      ext x
      rw [testMul_apply]
      by_cases hx : ∃ i, (m₁:ℝ) < |(x i : ℝ)|
      · rw [hbm x hx, mul_zero]
      · push Not at hx
        rw [hχ.one x fun i => (hx i).trans (by exact_mod_cast hm2), one_mul]
    have hε1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, C₃ * √ε ≤ θ := by
      have h1 := (Real.continuous_sqrt.tendsto 0).const_mul C₃
      rw [Real.sqrt_zero, mul_zero] at h1
      exact (h1.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hθ)
    have hnear := hc.near (M := m + 1) (χ := χ) hβ hν ha hsign hmo herg hmean hrank hTℓ hg hgL hb'c
      (fun f _ => hgb f) hχ.within hθ
    obtain ⟨ε, h1, h2, hε⟩ := (hnear.and (hε1.and
      (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)))).exists
    obtain ⟨R, h3, h4, h5⟩ := (h1.and ((hc.replace hβ.le hν.stationary hbal hg hgL hg0 (m + 1) χ hε hθ).and
      (hglob ε hε m ((Nat.le_ceil l₀).trans (by exact_mod_cast hm3)) (m + 1) χ hχ θ hθ))).exists
    have h6 := h3.2
    rw [hχb] at h6
    have a1 := abs_le.mp h6
    have a2 := abs_le.mp h4.2
    have a3 := abs_le.mp h5
    exact abs_le.mpr ⟨by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2],
      by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]⟩
  have h1 : κ * (s * ℓ₀ b) = 0 := by
    have h2 := (mul_eq_zero.mp hzero).resolve_left hq
    have h3 : ℓ b' = κ * (s * ℓ₀ b) := by
      change κ * ℓ₀ (s • b) = _
      rw [map_smul, smul_eq_mul]
    rwa [h3] at h2
  exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hs.ne' hne)

/-- The plane bound of an ordered phase from the balanced potentials. -/
theorem hasPlaneBound_of_inputs (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hν : IsPhase β ν) (he : magnetization ν = spontaneousMagnetization N β • e.val)
    (hb : Balances β ν) : HasPlaneBound β ν e := by
  intro X Y hXY hY hX ρ A hρ hA
  refine le_of_eq ((plane_response_eq hN hβ hν hm he hb hXY hY hX hρ hA).trans ?_)
  rw [he, real_inner_smul_right]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
