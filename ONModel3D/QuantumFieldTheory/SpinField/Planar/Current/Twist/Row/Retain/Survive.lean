module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Survive.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Estimate

/-! From the time law and a local lower bound for the terminal row to
a single survival estimate for all depths. Compactness uses only the
angular variable, the scale and the laws of the real clocks. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open Filter MeasureTheory QFTInfra.Foundation NonGaussian Threshold
open Bridge (response response_nonneg)
open Bridge.Marked (law_real)
open Bridge.Prediction (region region_mono mem_region)
open Harmonic (Limit.Joint Volume.mass)
open Height.Wave (Space)
open Long (rootMass)
open Long.Cone.State hiding Arrival Demand LimitOn extract_on select_on first_lower_on covered survive_limit
open StatisticalMechanics.PhaseDiagram (Pressure.box_card)
open scoped Topology ENNReal InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {η ρ : ℝ} {r : Demand}

section

variable {S : Arrival} {v : ℕ} {d : ℝ}

theorem Ready.moment_zero (h : S.Ready M v) (f w : Space → ℝ) :
    S.moment ν v f w 0 =
      (∑ b, f (place v S.o (S.loc b)) * response S.graph S.q S.a b) / S.row v := by
  simp only [moment,pow_zero,integral_const,smul_eq_mul,mul_one,law_real _ _ _ h.nonneg]

theorem Ready.mass_lower (h : S.Ready M v) (hM : 16 ≤ M) (hd : 0 < d)
    (hl : ∀ b ∈ S.panel v, d * S.row v ≤ ((2:ℝ)^v)^3 * response S.graph S.q S.a b)
    (w : Space → ℝ) : d ≤ S.moment ν v (plateau 2) w 0 := by
  rw [h.moment_zero,le_div_iff₀ h.row_pos]
  let T := (region S.o (2^v)).image S.P
  have hsub : region S.o (2^v) ⊆ Relative.Probe.frame S.o v :=
    (region_mono _ (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 8))).trans
      (Relative.Probe.frame_inside _ _)
  have hr (x : Site) (hx : x ∈ region S.o (2^v)) : S.loc (S.P x) = x :=
    h.right _ (panel_subset hM (hsub hx))
  have ht (b : S.I) (hb : b ∈ T) : S.loc b ∈ region S.o (2^v) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    rwa [hr x hx]
  have hcard : ((2:ℝ)^v)^3 ≤ T.card := by
    have hc : T.card = (2*2^v+1)^3 := by
      have hinj : Set.InjOn S.P (region S.o (2^v)) := fun x hx y hy he =>
        (hr x hx).symm.trans ((congrArg S.loc he).trans (hr y hy))
      unfold T
      rw [Finset.card_image_of_injOn hinj,region,
        Finset.card_image_of_injective _ (add_right_injective S.o),Pressure.box_card]
    rw [hc]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [show (0:ℝ) < 2^v by positivity]) 3
  have hp : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hb (b : S.I) (hb : b ∈ T) : d * S.row v / ((2:ℝ)^v)^3 ≤ response S.graph S.q S.a b :=
    (div_le_iff₀' hp).mpr (hl b (mem_panel.mpr (hsub (ht b hb))))
  calc
    d * S.row v ≤ T.card • (d * S.row v / ((2:ℝ)^v)^3) := by
      rw [nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hp,mul_comm]
      exact mul_le_mul_of_nonneg_right hcard (mul_pos hd h.row_pos).le
    _ ≤ ∑ b ∈ T, response S.graph S.q S.a b := Finset.card_nsmul_le_sum _ _ _ hb
    _ = ∑ b ∈ T, plateau 2 (place v S.o (S.loc b)) * response S.graph S.q S.a b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [plateau_one (Long.Cone.State.Arrival.place_le (mem_region.mp (ht b hb))),one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun b _ _ => mul_nonneg (plateau_mem ..).1 (response_nonneg _ _ _ _)

end

section

variable {P : ℕ → Prop} {Q : ℕ → ℕ → Arrival → Prop}

/-- A failure at arbitrarily small damage and arbitrarily large scales
survives on one joint limit. -/
private theorem extract_on (hν : IsFreeBoundaryState betaChi ν) (hw : Long.Profile.Scope ν η P)
    (_hη : 0 < η) (hη' : η < 1/8)
    (h : ∀ n : ℕ, ∃ᶠ v in atTop, P v ∧ ∃ S : Arrival, S.Ready M v ∧ S.Wide r v ∧
      S.Small ν ρ v (1/((n:ℝ)+1)) ∧ ¬Q n v S) :
    ∃ (k v : ℕ → ℕ) (S : ℕ → Arrival), StrictMono k ∧ Limit.Joint ν η atTop v ∧
      (∀ᶠ i in atTop, P (v i)) ∧
      (∀ i, (S i).Ready M (v i)) ∧ (∀ i, (S i).Wide r (v i)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (S i).Small ν ρ (v i) ε) ∧
      ∀ i, ¬Q (k i) (v i) (S i) := by
  have hh (n : ℕ) := frequently_atTop.mp (h n) n
  choose v hv hs S hS hr he hp using hh
  obtain ⟨C,hC,hc⟩ := hw.control hν hη'
  have hg : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  obtain ⟨k,hk,hj⟩ := Harmonic.Limit.extract (ν := ν) (η := η) (v := v)
    ⟨hν,hg,.of_forall fun i => hw.selected _ (hs i),C,hC,⟨P,.of_forall hs,hc⟩⟩
  refine ⟨k,v ∘ k,S ∘ k,hk,hj,.of_forall fun i => hs (k i),
    fun i => hS _,fun i => hr _,fun ε hε => ?_,fun i => hp _⟩
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  exact (hS _).small_mono hν (he _) (le_of_lt hi)

/-- The form with a fixed target on every joint limit. -/
theorem select_on (hν : IsFreeBoundaryState betaChi ν) (hw : Long.Profile.Scope ν η P)
    (hη : 0 < η) (hη' : η < 1/8)
    (h : ∀ (k v : ℕ → ℕ) (S : ℕ → Arrival), StrictMono k → Limit.Joint ν η atTop v →
      (∀ᶠ i in atTop, P (v i)) →
      (∀ i, (S i).Ready M (v i)) → (∀ i, (S i).Wide r (v i)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (S i).Small ν ρ (v i) ε) →
      ∃ i, Q (k i) (v i) (S i)) :
    ∃ n : ℕ, ∀ᶠ v in atTop, P v → ∀ S : Arrival, S.Ready M v → S.Wide r v →
      S.Small ν ρ v (1/((n:ℝ)+1)) → Q n v S := by
  by_contra! hn
  obtain ⟨k,v,S,hk,hj,hv,hS,hr,he,hp⟩ := extract_on hν hw hη hη'
    (Q := Q) (M := M) (ρ := ρ) (r := r) hn
  obtain ⟨i,hi⟩ := h k v S hk hj hv hS hr he
  exact hp i hi

end

theorem first_lower_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8)
    (hM : 16 ≤ M) {R : Demand} (hlow : LowerOn M R P) (hs : LimitOn ν η M ρ R P) :
    ∃ n : ℕ, ∀ᶠ v in atTop, P v → ∀ S : Arrival, S.Ready M v →
      S.Wide R v → S.Small ν ρ v (1/((n:ℝ)+1)) →
        1/((n:ℝ)+1) ≤ S.moment ν v (plateau 4) (plateau 1) 1 := by
  obtain ⟨d,hd,hrow⟩ := hlow
  refine select_on hν hw hη hη' (Q := fun n v S =>
    1/((n:ℝ)+1) ≤ S.moment ν v (plateau 4) (plateau 1) 1) fun k v S hk hj hv hS hr he => ?_
  let 𝒰 := hyperfilter ℕ
  have hu : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨α,hα,-,h,hh,ht⟩ := hs v hj hv 𝒰 hu S hS hr fun ε hε => (he ε hε).filter_mono hu
  have hf : IsFiniteMeasure h := ⟨hh.trans_lt ENNReal.one_lt_top⟩
  have hz : d ≤ ∫ x, plateau 2 x ∂h := by
    have hl := ht (plateau 2) (plateau 1) ((plateau_window 2).mono (by norm_num))
      ((plateau_window 1).mono (by norm_num)) 0
    simp only [chain,Nat.factorial_zero,Nat.cast_one,one_mul,Function.iterate_zero,id_eq,
      smear,sub_zero] at hl
    refine ge_of_tendsto hl (Eventually.filter_mono hu ?_)
    filter_upwards [hj.grows.eventually hrow,hv] with i hi hP
    exact (hS i).mass_lower hM hd (hi hP _ (hS i) (hr i)) _
  have hc := chain_one hj hη hη' hα (smear_lipschitz hh 4).continuous
    (fun x => (smear_mem hh 4 x).1) (fun x => (smear_mem hh 4 x).2)
    fun x hx => hz.trans (smear_lower (by linarith))
  have hp := (mul_pos (mul_pos hα hd) (ball_pos hj hη hη' one_pos)).trans_le hc.1
  have hl := ht (plateau 4) (plateau 1) ((plateau_window 4).mono (by norm_num))
      ((plateau_window 1).mono (by norm_num)) 1
  have hr := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop
  exact ((hr.mono_left hu).eventually_lt hl hp).exists.imp fun i hi => le_of_lt hi

section

variable {S : Arrival} {m n : ℕ} {α B V : ℝ} {v : ℕ → ℕ} {e u : Space}

private theorem covered (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hB : 0 < B) (hu : ‖u - e‖ ≤ 1/(2*B)) (hn : m ≤ n)
    (hr : ∀ t ≤ m, B^4/(α * ball (lift (green ν v)) (((2:ℝ)^t)⁻¹)) ≤
      V * boxSum ν (2^n) / boxSum ν (2^(n-t))) :
    S.Covered ν n V (1/(4*B)) m u (rate (potential α (green ν v)) (((2:ℝ)^m)⁻¹) B e) := by
  intro b y hw
  let d := NonGaussian.Height.point (S.loc y) - NonGaussian.Height.point (S.loc b)
  let z := place n (S.loc b) (S.loc y)
  have hs := green_scale h hη hη'
  obtain ⟨h₁,h₂,h₃⟩ := shape_support (by positivity) hB (right_ne_zero_of_mul hw)
  obtain ⟨t,ht,hl,hg⟩ := dyadic_shell m h₁.le h₂
  have hp : (0:ℝ) < 2^n := by positivity
  have hd : d = (2:ℝ)^n • z := by
    change _ = (2:ℝ)^n • (((2:ℝ)^n)⁻¹ • d)
    rw [smul_inv_smul₀ hp.ne']
  have hv : (2:ℝ)^(n-t) = (2:ℝ)^n * ((2:ℝ)^t)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity),← pow_add,Nat.sub_add_cancel (ht.trans hn)]
  have hz : ‖d‖ = (2:ℝ)^n * ‖z‖ := by rw [hd,norm_smul,Real.norm_of_nonneg hp.le]
  refine ⟨t,ht,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩,?_⟩
  · change _ ≤ ‖d‖
    rw [hz,hv]
    exact mul_le_mul_of_nonneg_left hl hp.le
  · change ‖d‖ < _
    rw [hz,hv,mul_left_comm]
    exact mul_lt_mul_of_pos_left hg hp
  · change _ < ⟪u,d⟫_ℝ
    rw [hd,inner_smul_right,hv,mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ hp
    have hc := (abs_le.mp (abs_real_inner_le_norm (u-e) z)).1
    rw [inner_sub_left] at hc
    have hq := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
    have hf := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/(4*B))
    have hi : ‖z‖/B = 1/(2*B)*‖z‖ + 2*(1/(4*B)*‖z‖) := by field_simp; ring
    have hk : 0 < 1/(4*B)*‖z‖ := mul_pos (by positivity) (by linarith only [h₁,show (0:ℝ) < (2^m)⁻¹ by positivity])
    change ‖z‖/B < ⟪e,z⟫_ℝ at h₃
    linarith only [hc,hq,hf,hi,hk,h₃]
  refine le_trans ?_ (hr t ht)
  have hb : 0 < ((2:ℝ)^t)⁻¹ := by positivity
  rw [rate,ball_potential]
  refine (mul_le_of_le_one_right (div_nonneg (by positivity)
    (mul_nonneg hα.le (hs.pos (hb.trans_le hl)).le)) (shape_mem ..).2).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hα (hs.pos hb))
    (mul_le_mul_of_nonneg_left (hs.mono hb hl) hα.le)

end

section

variable {α ξ V B C : ℝ} {m : ℕ} {v : ℕ → ℕ} {S : ℕ → Arrival} {e : ℕ → Space}

/-- Along one joint limit the survival at a fixed depth is eventually small. -/
private theorem survive_limit (hη : 0 < η) (hη' : η < 1/8) (hj : Limit.Joint ν η atTop v)
    (hS : ∀ i, (S i).Ready M (v i)) (he : ∀ i, ‖e i‖ = 1)
    {𝒰 : Ultrafilter ℕ} (hu : (𝒰 : Filter ℕ) ≤ atTop) (hα : 0 < α)
    (hpos : Bridged (potential α (green ν v))) {h : Measure Space} (hh : h Set.univ ≤ 1)
    (ht : ∀ f w : Space → ℝ, Window f 5 → Window w 2 → ∀ j : ℕ,
      Tendsto (fun i => (S i).moment ν (v i) f w j) 𝒰
        (𝓝 (chain (potential α (green ν v)) w (smear f h) j)))
    (hB : 8 ≤ B) (hC : 0 < C) (hξ : ∀ U : Space → ℝ, Kernel U →
      ∀ r : ℝ, 0 < r → r < 1/4 → ∀ e : Space, ‖e‖ = 1 →
      ∀ H : Space → ℝ, LipschitzWith 1 H → (∀ x, |H x| ≤ 1) →
      ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → ρ (Set.Iio 0) = 0 →
        (∀ j : ℕ, Integrable (fun t => t^j) ρ ∧ (∫ t, t^j ∂ρ) = chain U (rate U r B e) H j) →
        (∫ t, Real.exp (-t) ∂ρ) ≤ C * r^(-ξ) * Real.sqrt (ball U r / ball U 1))
    (hV₀ : 0 ≤ V) (hV : 4*B^4 < V*(α * Volume.mass ν atTop v 1)) (hm : 3 ≤ m) :
    ∀ᶠ i in (𝒰 : Filter ℕ), (S i).survive ν (v i) V (1/(4*B)) m (e i) ≤
      ENNReal.ofReal (6*C*((2:ℝ)^(ξ*m) * rootMass (boxSum ν) (v i) m) * (S i).row (v i)) := by
  have hf : IsFiniteMeasure h := ⟨hh.trans_lt ENNReal.one_lt_top⟩
  have hb : 0 < B := by linarith
  have hsph : Metric.sphere (0:Space) 1 ∈ 𝒰.map e :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun i => mem_sphere_zero_iff_norm.mpr (he i))
  obtain ⟨u,hu₁,hu₂⟩ := (isCompact_sphere (0:Space) 1).ultrafilter_le_nhds' (𝒰.map e) hsph
  have hue : Tendsto e 𝒰 (𝓝 u) := hu₂
  let U := potential α (green ν v)
  let r := ((2:ℝ)^m)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/4 := by
    unfold r
    rw [one_div]
    refine inv_strictAnti₀ (by norm_num) (lt_of_lt_of_le (by norm_num : (4:ℝ) < 2^3) ?_)
    exact pow_le_pow_right₀ (by norm_num) hm
  let w := rate U r B u
  have hw : Window w 2 := window_rate hj hη hη' hα hr B u
  let μ := fun i => (S i).law ν (v i) (plateau 4) w
  have hfin (i : ℕ) : IsFiniteMeasure (μ i) := (hS i).law_finite
  have hmom (i j : ℕ) := (hS i).law_moment hj.free (fun x => (plateau_mem 4 x).1) hw.nonneg j
  obtain ⟨τ,hτ,h₀,hτm,hlim⟩ := limit_law (μ := μ) (𝒰 := 𝒰)
    (fun i => (hS i).law_support hj.free hw.nonneg) (fun i j => (hmom i j).1)
    (fun j => (ht (plateau 4) w ((plateau_window 4).mono (by norm_num)) hw j).congr
      fun i => (hmom i j).2.symm)
  have hbound := hξ U (green_kernel hj hη hη' hα hpos) r hr hr' u
    (mem_sphere_zero_iff_norm.mp hu₁) (smear (plateau 4) h) (smear_lipschitz hh 4)
    (fun x => by rw [abs_of_nonneg (smear_mem hh 4 x).1]; exact (smear_mem hh 4 x).2) τ hτ h₀ hτm
  have hq : ball U r / ball U 1 = ball (lift (green ν v)) r / ball (lift (green ν v)) 1 := by
    rw [ball_potential,ball_potential,mul_div_mul_left _ _ hα.ne']
  let X := Real.sqrt (ball (lift (green ν v)) r / ball (lift (green ν v)) 1)
  have hX : 0 < X := Real.sqrt_pos.mpr (div_pos (ball_pos hj hη hη' hr) (ball_pos hj hη hη' one_pos))
  have hp : 0 < (2:ℝ)^(ξ*m) := by positivity
  rw [hq,depth_power] at hbound
  have hrate : ∀ᶠ i in atTop, ∀ t ∈ Finset.range (m+1),
      B^4/(α * ball (lift (green ν v)) (((2:ℝ)^t)⁻¹)) ≤
        V * boxSum ν (2^(v i)) / boxSum ν (2^(v i-t)) :=
    (Filter.eventually_all_finset _).mpr fun t _ => shell_rate hj hη hη' hα (by positivity) hV t
  have hnear : ∀ᶠ i in (𝒰 : Filter ℕ), ‖e i - u‖ ≤ 1/(2*B) := by
    have hd := (hue.sub_const u).norm
    rw [sub_self,norm_zero] at hd
    exact (hd.eventually (gt_mem_nhds (by positivity : 0 < 1/(2*B)))).mono fun _ h => le_of_lt h
  have hsmall : ∀ᶠ i in (𝒰 : Filter ℕ), (∫ t, Real.exp (-t) ∂μ i) < 2*(C * (2:ℝ)^(ξ*m) * X) :=
    hlim.eventually (gt_mem_nhds (hbound.trans_lt (by
      have : 0 < C * (2:ℝ)^(ξ*m) * X := by positivity
      linarith)))
  filter_upwards [hrate.filter_mono hu,hnear,hsmall,(root_limit hj hη hη' m).filter_mono hu,
    (hj.grows.eventually_ge_atTop m).filter_mono hu] with i h₁ h₂ h₃ h₄ h₅
  have hc : (S i).Covered ν (v i) V (1/(4*B)) m (e i) w := covered hj hη hη' hα hb h₂ h₅
    fun t ht => h₁ t (Finset.mem_range.mpr (by omega))
  refine ((hS i).survive_le hj.free hV₀ hw.nonneg hc).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right (h₃.le.trans ?_) (hS i).row_pos.le
  have h₆ := mul_le_mul_of_nonneg_left h₄.le (by positivity : 0 ≤ 2*(C * (2:ℝ)^(ξ*m)))
  change 2*(C*(2:ℝ)^(ξ*m)) * X ≤ _ at h₆
  linarith only [h₆]

end

theorem survival_on {ξ : ℝ} {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8) (hξ : 0 < ξ)
    (hM : 16 ≤ M) (hlow : LowerOn M r P) (hs : LimitOn ν η M ρ r P) (hp : PotentialBound) :
    ∃ V c A : ℝ, 0 < V ∧ 0 < c ∧ c ≤ 1 ∧ 0 < A ∧ SurvivalOn ν η ρ ξ M r V c A P := by
  obtain ⟨b,C,hb,hC,hbound⟩ := hp ξ hξ
  obtain ⟨n₀,hfirst⟩ := first_lower_on hν hw hη hη' hM hlow hs
  let κ := 1/((n₀:ℝ)+1)
  have hκ : 0 < κ := by unfold κ; positivity
  have hb₀ : 0 < b := by linarith
  refine ⟨16*b^4/κ+1,1/(4*b),6*C,by positivity,by positivity,
    (div_le_one (by positivity)).mpr (by linarith),by positivity,fun m hm => ?_⟩
  refine select_on hν hw hη hη' (Q := fun n v S => ∀ e : Space, ‖e‖ = 1 →
    S.survive ν v (16*b^4/κ+1) (1/(4*b)) m e ≤
      ENNReal.ofReal (6*C * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m) * S.row v))
      fun k v S hk hj hv hS hr he => ?_
  by_contra! hbad
  choose e he₁ he₂ using hbad
  let 𝒰 := hyperfilter ℕ
  have hu : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨α,hα,hpos,h,hh,ht⟩ := hs v hj hv 𝒰 hu S hS hr fun ε hε => (he ε hε).filter_mono hu
  have hf : IsFiniteMeasure h := ⟨hh.trans_lt ENNReal.one_lt_top⟩
  have hl := ht (plateau 4) (plateau 1) ((plateau_window 4).mono (by norm_num))
      ((plateau_window 1).mono (by norm_num)) 1
  have hκl : κ ≤ chain (potential α (green ν v)) (plateau 1) (smear (plateau 4) h) 1 := by
    refine ge_of_tendsto hl (Eventually.filter_mono hu ?_)
    filter_upwards [hj.grows.eventually hfirst,hv,he κ hκ] with i h₁ h₂ h₃
    exact h₁ h₂ (S i) (hS i) (hr i) h₃
  have hu₁ := (chain_one hj hη hη' hα (d := 0) (smear_lipschitz hh 4).continuous
    (fun x => (smear_mem hh 4 x).1) (fun x => (smear_mem hh 4 x).2)
    fun x _ => (smear_mem hh 4 x).1).2
  have hs₂ := ball_scale (green_yukawa hj hη hη').choose_spec (green_integrable hj hη.le) one_le_two 1
  rw [mul_one] at hs₂
  have hm₁ := ball_le_mass hj hη hη' 1
  have hmass : κ/4 ≤ α * Volume.mass ν atTop v 1 := by
    have h₁ := mul_le_mul_of_nonneg_left (hs₂.trans (mul_le_mul_of_nonneg_left hm₁ (by positivity))) hα.le
    linarith only [hκl,hu₁,h₁]
  have hV : 4*b^4 < (16*b^4/κ+1)*(α * Volume.mass ν atTop v 1) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hmass (by positivity))
    have : (16*b^4/κ+1)*(κ/4) = 4*b^4 + κ/4 := by field_simp; ring
    rw [this]
    linarith only [hκ]
  have hfin := survive_limit hη hη' hj hS he₁ hu hα hpos hh ht hb hC hbound (by positivity) hV hm
  obtain ⟨i,hi⟩ := hfin.exists
  exact (he₂ i).not_ge hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
