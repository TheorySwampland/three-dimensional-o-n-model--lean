module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Cap

/-! A focused window at every small scale on which two marks before the origin have asymptotically the mass of a constant time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Leg Mark Forked limitField magnet double Setting Shell Round lawful belt belt_compact tower)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t C δ ρ P Q : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {b B ψ φ : Point 2 → ℝ}


/-- A window of the lattice coordinates read in space. -/
def lifted (ψ : Point 2 → ℝ) (x : Space) : ℝ := ψ x.ofLp

theorem lifted_window (hψ : Continuous ψ) (h₀ : ∀ y, 0 ≤ ψ y) (h : ∀ y, ψ y ≠ 0 → ‖y‖ ≤ ρ) : Window (lifted ψ) (2*ρ) :=
  ⟨hψ.comp (PiLp.continuous_ofLp 2 _),fun x => h₀ _,fun x hx => by
    by_contra hn
    have h₁ := h _ hn
    have h₂ := le_flat x
    linarith only [hx,h₁,h₂]⟩

theorem core_anti (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (x y : Space) (hx : x ≠ 0) (h : ‖x‖ ≤ ‖y‖) :
    clean (green ν v) y ≤ clean (green ν v) x := by
  obtain ⟨μ,hμ⟩ := green_yukawa hj hη hη'
  have hy : y ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h)
  rw [clean_eq hx,clean_eq hy]
  exact yukawa_anti hμ hx h

/-- The potential of a lifted window as a mass. -/
theorem pot_mass (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hψ : Continuous ψ) (h₀ : ∀ y, 0 ≤ ψ y) (h : ∀ y, ψ y ≠ 0 → ‖y‖ ≤ ρ)
    (y : Space) : ENNReal.ofReal (pot (clean (green ν v)) (lifted ψ) y) = Local.mass ψ fun z => core ν v (z-y.ofLp) := by
  have hG := regular hj hη hη'
  have hi := pot_integrable hG (lifted_window hψ h₀ h) y
  rw [pot,ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => mul_nonneg (hG.nonneg _) (h₀ _)),
    ← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  refine lintegral_congr fun z => ?_
  have e : clean (green ν v) (y-WithLp.toLp 2 z) = core ν v (z-y.ofLp) := by
    rw [← hG.even,neg_sub]
    rfl
  rw [e,mul_comm]
  exact ENNReal.ofReal_mul (h₀ z)

variable (W : World ν η 𝒰 v)
include W

/-- The potential of a shell is bounded at the points of the shell. -/
theorem shell_seen (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hT : Forked ν 𝒰 v α) (hα : 0 < α) (ht : 0 < t)
    (hB : Leg t B) (h₀ : B ≠ 0) (hδ : 2*δ < t) : ∃ K : ℝ, 0 ≤ K ∧ ∀ φ, Round (limitField ν 𝒰 v t) t B P Q δ φ → ∀ y : Space, φ y.ofLp ≠ 0 →
      pot (clean (green ν v)) (lifted φ) y ≤ K*P := by
  have hη := W.pos
  have hη' := W.small
  have hL := lawful W ht
  obtain ⟨K,hK,hk⟩ := hL.inverse_bound hB h₀ hδ
  refine ⟨K/α,by positivity,fun φ hφ y hy => ?_⟩
  have hP := hφ.bound
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),pot_mass hj hη hη' hφ.mark.continuous hφ.mark.nonneg hφ.tiny]
  have h₁ : Local.mass φ (fun z => core ν v (z-y.ofLp)) ≤ Local.mass φ fun z => K/α*(limitField ν 𝒰 v t).w B 0 (z-y.ofLp) := by
    refine Local.mass_le fun z hz => ?_
    have n₁ := hφ.tiny z hz
    have n₂ := hφ.tiny _ hy
    have n₃ : ‖z-y.ofLp‖ ≤ 2*δ := (norm_sub_le _ _).trans (by linarith only [n₁,n₂])
    by_cases hzy : z-y.ofLp = 0
    · rw [hzy]
      have : core ν v 0 = 0 := by
        change clean (green ν v) (WithLp.toLp 2 (0:Point 2)) = 0
        exact clean_zero
      rw [this]
      exact mul_nonneg (by positivity) (hL.w_nonneg hB _ _)
    · rw [arm_magnet W hj h𝒰 hT B ht (n₃.trans_lt hδ) hzy]
      have hA := hL.positive_A B _ hB h₀ (n₃.trans_lt hδ)
      have h₂ := hk _ n₃
      rw [leg_magnet W hB (n₃.trans_lt hδ)] at hA h₂
      have hc := core_nonneg hj hη hη' (z-y.ofLp)
      rw [inv_le_iff_one_le_mul₀ hA] at h₂
      have := mul_le_mul_of_nonneg_left h₂ hc
      have e : K/α*(α*(core ν v (z-y.ofLp)*magnet ν 𝒰 v B (z-y.ofLp))) = core ν v (z-y.ofLp)*(K*magnet ν 𝒰 v B (z-y.ofLp)) := by field_simp
      rw [e]
      linarith only [this]
  refine h₁.trans ?_
  rw [Local.mass_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (hφ.arm_at _ hy) _

/-- Focused windows on which two marks before the origin have the mass of a constant time. -/
theorem exists_focus (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hT : Forked ν 𝒰 v α) (hα : 0 < α) (ht : 0 < t)
    (hb : Continuous b) (hb₀ : 0 ≤ b) (hs : ∀ q, b q ≠ 0 → q ∈ belt t (64*t)) (h₀ : b ≠ 0) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∃ Ψ, Focus (clean (green ν v)) C₀ Ψ δ ∧ (∃ r : ℝ, 0 < r ∧ ∀ x, Ψ x ≠ 0 → r ≤ ‖x‖) ∧
        2*double (flatten Ψ) (fun y => flatten Ψ y*core ν v y) ((limitField ν 𝒰 v t).n b b) ≤ ENNReal.ofReal (α^2*magnet ν 𝒰 v b 0^2+ε) := by
  have hη := W.pos
  have hη' := W.small
  have hG := regular hj hη hη'
  have F := (Local.settled W).frame W ht le_rfl
  obtain ⟨C,d,c₀,ψ,hd,hc₀,S,_,low⟩ := F.setting (κ := 1) one_pos le_rfl
  have hK : ∀ q ∈ belt t (64*t), 4*t ≤ ‖q‖ := fun q hq => hq.1
  have hbH := (Local.tower_held belt_compact hK ht hb hb₀ hs).shrink hd
  let V : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have S₀ := S V Nat.hyperfilter_le_atTop
  have hSh := S₀.shell
  obtain ⟨g,hg,hmix⟩ := exists_mixture W hj h𝒰 hT hα ht S hc₀ low hbH h₀
  obtain ⟨N,hN,hcap⟩ := pot_cap
  obtain ⟨K,hK₀,hseen⟩ := shell_seen (P := C) (Q := C) W hj h𝒰 hT hα ht S₀.master S₀.nonzero S₀.half
  have hC := hSh.bound
  refine ⟨N*(K*C)/g+1,by positivity,fun δ hδ ε hε => ?_⟩
  obtain ⟨m,k,u,hu,hone,hug,hsm,hD⟩ := hmix (δ/2) (half_pos hδ) ε hε
  let Φ : Point 2 → ℝ := ∑ i ∈ Finset.range m, u i • ψ (k i)
  have eΦ (y : Point 2) : Φ y = ∑ i ∈ Finset.range m, u i*ψ (k i) y := by
    simp only [Φ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hΦ₀ (y : Point 2) : 0 ≤ Φ y := by
    rw [eΦ]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) ((hSh.mark _).nonneg y)
  have hΦc : Continuous Φ := by
    have : Φ = fun y => ∑ i ∈ Finset.range m, u i*ψ (k i) y := funext eΦ
    rw [this]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hSh.mark _).continuous
  have hΦs (y : Point 2) (hy : Φ y ≠ 0) : ∃ i ∈ Finset.range m, ψ (k i) y ≠ 0 := by
    by_contra! hn
    exact hy (by rw [eΦ]; exact Finset.sum_eq_zero fun i hi => by rw [hn i hi,mul_zero])
  have hΦn (y : Point 2) (hy : Φ y ≠ 0) : ‖y‖ ≤ δ/2 := by
    obtain ⟨i,_,hi⟩ := hΦs y hy
    exact hsm i y hi
  have hw (i : ℕ) : Window (lifted (ψ (k i))) (2*d) := lifted_window (hSh.mark _).continuous (hSh.mark _).nonneg (hSh.tiny _)
  have hpot (x : Space) : pot (clean (green ν v)) (lifted Φ) x = ∑ i ∈ Finset.range m, u i*pot (clean (green ν v)) (lifted (ψ (k i))) x := by
    have hs := integral_finsetSum (μ := volume) (Finset.range m) (f := fun i z => u i*(clean (green ν v) (x-z)*lifted (ψ (k i)) z))
      fun i _ => (pot_integrable hG (hw i) x).const_mul (u i)
    simp only [pot,← integral_const_mul]
    rw [← hs]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [lifted,eΦ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨lifted Φ,⟨?_,?_,fun x => ?_⟩,?_,hD⟩
  · have := lifted_window hΦc hΦ₀ hΦn
    rwa [mul_div_cancel₀ δ two_ne_zero] at this
  · have h₁ : ∫ z, clean (green ν v) z*lifted Φ z = pot (clean (green ν v)) (lifted Φ) 0 := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      change clean (green ν v) z*lifted Φ z = clean (green ν v) (0-z)*lifted Φ z
      rw [zero_sub,hG.even]
    rw [h₁,hpot,← hone]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have h₂ := pot_mass hj hη hη' (hSh.mark (k i)).continuous (hSh.mark (k i)).nonneg (hSh.tiny (k i)) 0
    have h₃ : (fun z => core ν v (z-(0:Space).ofLp)) = core ν v := funext fun z => congrArg _ (sub_zero z)
    rw [h₃,weight_top hj hη hη' hSh.mark] at h₂
    have h₄ : 0 ≤ weightOf ν v ψ (k i) := ENNReal.toReal_nonneg
    have h₅ := hG.pot_nonneg (hw i).nonneg 0
    exact (ENNReal.ofReal_eq_ofReal_iff h₅ h₄).mp h₂
  · rw [hpot]
    have h₁ (i : ℕ) : pot (clean (green ν v)) (lifted (ψ (k i))) x ≤ N*(K*C) :=
      hcap _ _ _ _ hG (core_anti hj hη hη') (hw i) (by positivity) (fun y hy => hseen _ (hSh.round _) y hy) x
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (hu i)).trans ?_
    rw [← Finset.sum_mul]
    have h₂ := mul_le_mul_of_nonneg_right hug (show 0 ≤ N*(K*C) by positivity)
    have h₃ : 1/g*(N*(K*C)) = N*(K*C)/g := by ring
    linarith only [h₂,h₃]
  · have hr (i : ℕ) := (hSh.mark (k i)).away
    choose r hr₀ hr using hr
    obtain ⟨r₀,h₁,h₂⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ i ∈ Finset.range m, r₀ ≤ r i := by
      rcases (Finset.range m).eq_empty_or_nonempty with he | he
      · exact ⟨1,one_pos,fun i hi => absurd hi (by rw [he]; exact Finset.notMem_empty i)⟩
      · obtain ⟨j,_,hj⟩ := (Finset.range m).exists_min_image r he
        exact ⟨r j,hr₀ j,hj⟩
    refine ⟨r₀,h₁,fun x hx => ?_⟩
    obtain ⟨i,hi,hi'⟩ := hΦs x.ofLp hx
    have h₃ := hr i _ hi'
    rw [sub_zero] at h₃
    exact (h₂ i hi).trans (h₃.trans (flat_le x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
