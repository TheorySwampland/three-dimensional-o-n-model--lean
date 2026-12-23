module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Result

/-! Pass the Rayleigh comparison through the approximants of a stable interaction. Any finite list of quadratic tilts, any inserted list and any real base point are allowed, and boundary directions follow by adding a small common field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics.LeeYang
open Truncation (StableAt tags continuous_tags reads_tags applyList adjust)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N} {v e w : Axis J N → ℝ}
  {H : (J → Spin N) → ℝ} {l k : List (Axis J N → ℝ)}

/-- The mean of an inserted list under a list of tilts, at the real base point v. -/
def reading (H : (J → Spin N) → ℝ) (i : Fin N) (l : List (Axis J N → ℝ))
    (v : Axis J N → ℝ) (k : List (Axis J N → ℝ)) : ℝ :=
  mean H (fun σ => (factors i l σ * tags i k σ * Complex.exp (signal i v σ)).re)

theorem limit [Nonempty J] (hH : Continuous H) (hv : v none = 0) {x : Axis J N → ℝ}
    {P : ℕ → MvPolynomial (Axis J N) ℝ} {M r : ℝ} (hx : x none = 1)
    (hr : Reads i x P (fun σ => (Real.exp (H σ + r) : ℂ)) M)
    (hl : ∀ u ∈ l, u none = 0) (hk : ∀ u ∈ k, u none = 0) :
    Tendsto (fun m => MvPolynomial.eval (x+v) (applyList k (tilts l (P m)))) atTop
      (𝓝 (Real.exp r * partition H * reading H i l v k)) := by
  obtain ⟨_,ha⟩ := reads_tilts hr hx hl
  obtain ⟨_,hb⟩ := reads_tags ha hk
  have ht := (Complex.continuous_re.tendsto _).comp (tendsto_shift hb hv)
  simp only [Function.comp_def,Complex.ofReal_re] at ht
  refine ht.trans (le_of_eq (congrArg 𝓝 ?_))
  have hc : Continuous fun σ => Complex.exp (signal i v σ) * (tags i k σ *
      (factors i l σ * (Real.exp (H σ + r) : ℂ))) :=
    (Complex.continuous_exp.comp (continuous_signal i v)).mul hb.1
  have hi := integral_re (integrable hc)
  simp only [RCLike.re_to_complex] at hi
  rw [← hi,reading,mean,mul_assoc,mul_div_cancel₀ _ (partition_pos hH).ne',← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : Complex.exp (signal i v σ) * (tags i k σ *
      (factors i l σ * (Real.exp (H σ + r) : ℂ))) =
      (Real.exp (H σ + r) : ℂ) * (factors i l σ * tags i k σ * Complex.exp (signal i v σ)) := by
    ring
  dsimp only
  rw [he,Complex.re_ofReal_mul,Real.exp_add]
  ring

theorem rayleigh_future [Nonempty J] (h : Admits i H) (hv : v none = 0)
    (he : e ∈ future J i) (hw : w ∈ future J i)
    (hl : ∀ u ∈ l, u ∈ future J i) (hk : ∀ u ∈ k, u ∈ future J i) :
    reading H i l v (e::w::k) * reading H i l v k ≤
      reading H i l v (w::k) * reading H i l v (e::k) := by
  obtain ⟨hH,x,P,M,r,hx,hs,hr⟩ := h
  have hL (j : List (Axis J N → ℝ)) (hj : ∀ u ∈ j, u ∈ future J i) :=
    limit hH hv hx hr (fun u hu => (hl u hu).1) (fun u hu => (hj u hu).1)
  have hwk : ∀ u ∈ w::k, u ∈ future J i := List.forall_mem_cons.mpr ⟨hw,hk⟩
  have hek : ∀ u ∈ e::k, u ∈ future J i := List.forall_mem_cons.mpr ⟨he,hk⟩
  have hewk : ∀ u ∈ e::w::k, u ∈ future J i := List.forall_mem_cons.mpr ⟨he,hwk⟩
  have hq := le_of_tendsto_of_tendsto ((hL _ hewk).mul (hL k hk)) ((hL _ hwk).mul (hL _ hek))
    (by
      filter_upwards [eventually_gt_atTop 0,(tendsto_level J).eventually_ge_atTop (k.length+1)]
        with m hm hd
      have ht : StableAt i (level J m) (tilts l (P m)) := StableAt.tilts (hs m hm) (by omega) hl
      exact StableAt.rayleigh (ht.walk he (x+v) hk (by omega)).1 he hw (x+v))
  have hc : 0 < Real.exp r * partition H := mul_pos (Real.exp_pos _) (partition_pos hH)
  rw [mul_mul_mul_comm _ (reading H i l v (e::w::k)),
    mul_mul_mul_comm _ (reading H i l v (w::k))] at hq
  exact le_of_mul_le_mul_left hq (mul_pos hc hc)

theorem continuous_signal_adjust (i : Fin N) (u v : Axis J N → ℝ) :
    Continuous fun p : ℝ × (J → Spin N) => signal i (adjust u p.1 v) p.2 := by
  simp only [adjust,signal_add,signal_smul]
  exact ((continuous_signal i v).comp continuous_snd).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul
      ((continuous_signal i u).comp continuous_snd))

theorem continuous_factors_adjust (i : Fin N) (u : Axis J N → ℝ) (l : List (Axis J N → ℝ)) :
    Continuous fun p : ℝ × (J → Spin N) => factors i (l.map (adjust u p.1)) p.2 := by
  induction l with
  | nil => exact continuous_const
  | cons v l ih =>
    exact (continuous_const.sub ((continuous_signal_adjust i u v).pow 2)).mul ih

theorem continuous_tags_adjust (i : Fin N) (u : Axis J N → ℝ) (l : List (Axis J N → ℝ)) :
    Continuous fun p : ℝ × (J → Spin N) => tags i (l.map (adjust u p.1)) p.2 := by
  induction l with
  | nil => exact continuous_const
  | cons v l ih => exact (continuous_signal_adjust i u v).mul ih

theorem reading_adjust (hH : Continuous H) (i : Fin N) (u v : Axis J N → ℝ)
    (l k : List (Axis J N → ℝ)) :
    Tendsto (fun s => reading H i (l.map (adjust u s)) v (k.map (adjust u s)))
      (𝓝[>] (0:ℝ)) (𝓝 (reading H i l v k)) := by
  have hc : Continuous fun s : ℝ =>
      reading H i (l.map (adjust u s)) v (k.map (adjust u s)) := by
    have hh : Continuous fun p : ℝ × (J → Spin N) =>
        (factors i (l.map (adjust u p.1)) p.2 * tags i (k.map (adjust u p.1)) p.2 *
          Complex.exp (signal i v p.2)).re * Real.exp (H p.2) :=
      (Complex.continuous_re.comp (((continuous_factors_adjust i u l).mul
        (continuous_tags_adjust i u k)).mul (Complex.continuous_exp.comp
          ((continuous_signal i v).comp continuous_snd)))).mul
        (Real.continuous_exp.comp (hH.comp continuous_snd))
    have hi := continuous_parametric_integral_of_continuous (μ := prior J N)
      (f := fun (s : ℝ) σ => (factors i (l.map (adjust u s)) σ * tags i (k.map (adjust u s)) σ *
        Complex.exp (signal i v σ)).re * Real.exp (H σ)) hh isCompact_univ
    simp only [Measure.restrict_univ] at hi
    exact hi.div_const _
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [show adjust u 0 = id from funext fun v => by simp [adjust],List.map_id] using ht

/-- Rayleigh comparison for causal directions, with any causal tilts and insertions. -/
theorem rayleigh_causal [Nonempty J] (h : Admits i H) (hv : v none = 0)
    (he : e ∈ causal J i) (hw : w ∈ causal J i)
    (hl : ∀ u ∈ l, u ∈ causal J i) (hk : ∀ u ∈ k, u ∈ causal J i) :
    reading H i l v (e::w::k) * reading H i l v k ≤
      reading H i l v (w::k) * reading H i l v (e::k) := by
  let u := beam (fun _ : J => 1) i
  have hu : u ∈ future J i := future_beam i (fun _ => one_pos)
  have ht (j) := reading_adjust h.1 i u v l j
  refine le_of_tendsto_of_tendsto ((ht _).mul (ht _)) ((ht _).mul (ht _)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hm (a : Axis J N → ℝ) (ha : a ∈ causal J i) : adjust u s a ∈ future J i :=
    causal_add_future ha (future_smul hu hs)
  have hj {j : List (Axis J N → ℝ)} (hj : ∀ a ∈ j, a ∈ causal J i) :
      ∀ a ∈ j.map (adjust u s), a ∈ future J i := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hm b (hj b hb)
  exact rayleigh_future h hv (hm e he) (hm w hw) (hj hl) (hj hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt
end
