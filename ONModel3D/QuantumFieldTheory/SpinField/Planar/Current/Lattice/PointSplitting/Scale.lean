module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Small

/-!
# Smallness at a fixed multiple of the length

Otherwise one could choose a sequence of pairs with growing ratios. All its
readings against separated spins tend to zero, first on a dense countable
list and then by continuity. The closure of local sources gives a
contradiction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ C B A : ℝ}

/-- A profile which vanishes on the countable list vanishes everywhere. -/
theorem profile_zero {n : ℕ → ℕ} {V : PointSource n} {H : PointSource.Family}
    (hH : V.Profile ν z H)
    (h : ∀ p : Item, Function.Injective (withCenter p.config) →
      H p.1 p.2.1 (withCenter p.config) = 0)
    (m : ℕ) (l : Fin m → Fin 2) (y : Config 2 m) (hy : Function.Injective (withCenter y)) :
    H m l (withCenter y) = 0 := by
  let U : Set (Config 2 m) := {y | Function.Injective (withCenter y)}
  have hc : Continuous fun y : Config 2 m => withCenter y :=
    continuous_const.finCons (A := fun _ : Fin (m + 1) => Point 2) continuous_id
  have hU : IsOpen U := (isOpen_injective_config (m + 1)).preimage hc
  have hf : ContinuousOn (fun y : Config 2 m => H m l (withCenter y)) U := fun w hw =>
    ((hH.analytic l hw).continuousAt.comp hc.continuousAt).continuousWithinAt
  have he : Set.EqOn (fun y : Config 2 m => H m l (withCenter y)) (fun _ => 0)
      (U ∩ Set.range (TopologicalSpace.denseSeq (Config 2 m))) := by
    rintro _ ⟨hw, k, rfl⟩
    exact h ⟨m, l, k⟩ hw
  exact he.of_subset_closure hf continuousOn_const Set.inter_subset_left
    ((TopologicalSpace.denseRange_denseSeq _).open_subset_closure_inter hU) hy

theorem own_small (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hq : QuadraticTransfer) (hA : 2 < A) (hc : TailControl ν A) (h4 : Fourth ν A) {e : ℝ}
    (he : 0 < e) : ∃ κ N : ℕ, 1 ≤ κ ∧ ∀ ξ : Site, N ≤ reach ξ →
      (((κ + 1) * reach ξ : ℕ) : ℝ) ^ 2 *
        prediction (residual ν ξ (direction ξ)) ((κ + 1) * reach ξ) ≤ e := by
  by_contra hn
  push Not at hn
  obtain ⟨D, hD, N₀, hN₀⟩ := residual_bound hi hB hq
  have hpick (j : ℕ) := exists_close hi hB (j + 1) (P := fun ξ => N₀ ≤ reach ξ ∧
      e < (((j + 1 + 1) * reach ξ : ℕ) : ℝ) ^ 2 *
        prediction (residual ν ξ (direction ξ)) ((j + 1 + 1) * reach ξ)) fun N => by
    obtain ⟨ξ, hξ, hlt⟩ := hn (j + 1) (max N N₀) (Nat.le_add_left 1 j)
    exact ⟨ξ, (le_max_left _ _).trans hξ, (le_max_right _ _).trans hξ, hlt⟩
  choose ξ v hξ hP hv hclose using hpick
  obtain ⟨v₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Point 2) 1).tendsto_subseq
    (x := v) fun j => mem_closedBall_zero_iff.mpr <|
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        (Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => v j k ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans (hv j).le
  let s (j : ℕ) : ℕ := (φ j + 1 + 1) * reach (ξ (φ j))
  have hr : Tendsto (fun j => reach (ξ (φ j))) atTop atTop :=
    tendsto_atTop_mono (fun j => (hφ.le_apply.trans (Nat.le_add_right _ 2)).trans (hξ (φ j)))
      tendsto_id
  have hs : ∀ N : ℕ, ∀ᶠ j in atTop, N * (reach (ξ (φ j)) + 1) ≤ s j := by
    intro N
    filter_upwards [eventually_ge_atTop (2 * N)] with j hj
    have h₁ : 1 ≤ reach (ξ (φ j)) := (Nat.le_add_left 1 _).trans (hξ (φ j))
    have h₂ : j ≤ φ j := hφ.le_apply
    calc
      _ ≤ N * (2 * reach (ξ (φ j))) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * N * reach (ξ (φ j)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hst : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by omega)) hr
  let ε := (A - 2) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hA)
  let V := source ν (fun j => ξ (φ j)) (fun j => direction (ξ (φ j))) (fun _ => D) s hs
  have hd : V.Degree (2 + ε) := by
    refine source_degree (fun _ => hD) hε fun j k h₁ h₂ => ?_
    have hr₁ : 1 ≤ reach (ξ (φ j)) := (Nat.le_add_left 1 _).trans (hξ (φ j))
    have hk : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    refine (hN₀ _ (hP (φ j)).1 k h₁).trans (le_mul_of_one_le_right hD.le ?_)
    refine Real.one_le_rpow ?_ hε.le
    rw [one_le_div hk]
    exact_mod_cast h₂
  obtain ⟨ψ, hψ, H, hH⟩ := hd.exists_profile hst hi.free hi.raw hi.limit hi.twist
  have hn' := hst.comp hψ.tendsto_atTop
  let θ (j : ℕ) : ℕ := φ (ψ j) + 1
  have hθ : Tendsto θ atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hinv : Tendsto (fun j => ((θ j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp hθ))
  have hv' := hlim.comp hψ.tendsto_atTop
  have hzero (p : Item) (hy : Function.Injective (withCenter p.config)) :
      H p.1 p.2.1 (withCenter p.config) = 0 := by
    have hm : Vanishing (mesh ∘ s ∘ ψ) := mesh_vanishing.comp hn'
    have hx : Tendsto (fun j => position (mesh (s (ψ j))) ∘
        (Fin.cons 0 (Stencil.site (mesh (s (ψ j))) ∘ p.config) : Fin (p.1 + 1) → Site)) atTop
        (𝓝 (withCenter p.config)) := by
      simp only [position_cons, position_zero]
      exact tendsto_const_nhds.finCons (A := fun _ : Fin (p.1 + 1) => Point 2)
        (Stencil.tendsto_config hm (tendsto_const_nhds (x := p.config)))
    have h₁ := hH.converges tendsto_id p.2.1 [] _ _ hy hx
    rw [one_mul] at h₁
    have h₂ := explicit_zero hi hB hθ (fun j => hv (φ (ψ j))) hv' p.2.1 hy
    have hinj : ∀ᶠ j in atTop, Function.Injective (Fin.cons 0
        (Fin.cons (((θ j : ℝ) + 1)⁻¹ • v (φ (ψ j))) p.config) : Config 2 (p.1 + 2)) := by
      have hw : Tendsto (fun j => ((θ j : ℝ) + 1)⁻¹ • v (φ (ψ j))) atTop (𝓝 0) := by
        have h := hinv.smul hv'
        rwa [zero_smul] at h
      have hopen := ((isOpen_injective_config (p.1 + 1)).preimage
        ((continuous_id (X := Point 2)).finCons (A := fun _ : Fin (p.1 + 1) => Point 2)
          (continuous_const (y := p.config)))).mem_nhds hy
      filter_upwards [hw.eventually hopen] with j hj
      refine Fin.cons_injective_iff.mpr ⟨?_, hj⟩
      rintro ⟨i, h₀⟩
      revert h₀
      refine Fin.cases (fun h₀ => ?_) (fun i h₀ => ?_) i
      · rw [Fin.cons_zero] at h₀
        have hne : v (φ (ψ j)) ≠ 0 := by
          intro h
          have hr := hv (φ (ψ j))
          rw [h] at hr
          norm_num [radius] at hr
        exact smul_ne_zero (by positivity) hne h₀
      · rw [Fin.cons_succ] at h₀
        exact (Fin.cons_injective_iff.mp hy).1 ⟨i, h₀⟩
    have h₃ : Tendsto (fun j => reading ν z (ξ (φ (ψ j))) (θ j) p) atTop (𝓝 0) := by
      have hdiff : Tendsto (fun j => reading ν z (ξ (φ (ψ j))) (θ j) p -
          value K G Δ B (θ j) (v (φ (ψ j))) p) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hinv
        filter_upwards [hinj, hθ.eventually_ge_atTop (Encodable.encode p)] with j hj hj'
        exact hclose (φ (ψ j)) p hj' hj
      have h := hdiff.add h₂
      rw [add_zero] at h
      exact h.congr fun j => sub_add_cancel _ _
    have h₄ := h₃.div_const D
    rw [zero_div] at h₄
    refine tendsto_nhds_unique h₁ (h₄.congr fun j => ?_)
    change _ = V.mixedWord ν z p.2.1 (ψ j) (Fin.cons 0 _)
    rw [PointSource.mixedWord_zero]
    change (s (ψ j) : ℝ) ^ 2 * pairing ν _ _ / D =
      pairing ν (((s (ψ j) : ℝ) ^ 2 / D) • residual ν (ξ (φ (ψ j))) (direction (ξ (φ (ψ j))))) _
    rw [pairing_smul]
    ring
  have hnull := vanishes hi.free hi.raw hi.limit hi.twist hi.box hc h4 (by linarith)
    (by dsimp only [ε]; linarith : 2 + ε < A) hn' (hd.along hψ.tendsto_atTop)
    (invisible_of_profile hi.free hi.raw hi.limit hn' hH (profile_zero hH hzero))
  obtain ⟨j, hj⟩ := (null_uniform hi.twist hn' hnull one_pos
    (by positivity : 0 < e / (2 * D))).exists
  have hp := hj (s (ψ j)) (by rw [one_mul]; rfl)
  change prediction (((s (ψ j) : ℝ) ^ 2 / D) •
    residual ν (ξ (φ (ψ j))) (direction (ξ (φ (ψ j))))) (s (ψ j)) ≤ _ at hp
  rw [prediction_smul, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_div_iff₀ hD (by positivity)] at hp
  have hlt := (hP (φ (ψ j))).2
  change e < (s (ψ j) : ℝ) ^ 2 * prediction _ (s (ψ j)) at hlt
  nlinarith only [hp, hlt, hD, he, mul_pos he hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
