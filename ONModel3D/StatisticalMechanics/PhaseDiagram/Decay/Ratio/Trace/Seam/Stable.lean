module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Root
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Rayleigh

/-! The two inequalities of real-rooted polynomials for the consecutive source readings
of a stable interaction, at any real base source and with any causal insertions,
traceaxis/pole.md (2). The base source carries the signed direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open Filter MeasureTheory
open scoped Topology
open MvPolynomial (affineLineRestriction)
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading limit tilts reading_adjust)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (StableAt StableAt.walk
  applyList adjust)

variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N} {v e w x : Axis J N → ℝ} {d : ℕ}
  {P : MvPolynomial (Axis J N) ℝ} {H : (J → Spin N) → ℝ} {k : List (Axis J N → ℝ)}

/-- The Taylor coefficients of a polynomial along a line. -/
def along (P : MvPolynomial (Axis J N) ℝ) (e x : Axis J N → ℝ) (n : ℕ) : ℝ :=
  MvPolynomial.eval x ((dir e)^[n] P) / n.factorial

theorem coeff_along (P : MvPolynomial (Axis J N) ℝ) (e x : Axis J N → ℝ) :
    (affineLineRestriction x e P).coeff = along P e x := by
  funext n
  rw [along, ← QuantumFieldTheory.SpinField.NonGaussian.LeeYang.coeff_line, mul_div_cancel_left₀ _
    (by exact_mod_cast n.factorial_ne_zero)]

theorem square_along (h : StableAt i d P) (he : e ∈ future J i) (x : Axis J N → ℝ) :
    0 ≤ square (along P e x) := by
  rw [← coeff_along]
  exact square_nonneg ((h.2 e he).2 x)

theorem hankel_along (h : StableAt i d P) (hd : 0 < d) (he : e ∈ future J i)
    (hw : w ∈ future J i) (x : Axis J N → ℝ) :
    0 ≤ hankel (along P e x) (along (dir w P) e x) := by
  have hc (Q : MvPolynomial (Axis J N) ℝ) :
      Tendsto (fun t : ℝ => along Q e (x + t • e)) (𝓝[≠] 0) (𝓝 (along Q e x)) := by
    refine tendsto_pi_nhds.mpr fun n => Tendsto.div_const ?_ _
    have hh := (((dir e)^[n] Q).continuous_eval.comp (show Continuous fun t : ℝ => x + t • e from
      continuous_const.add (continuous_id.smul continuous_const))).tendsto 0
    simp only [Function.comp_def, zero_smul, add_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, MvPolynomial.eval (x + t • e) P ≠ 0 := by
    filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite
      (line_ne_zero h.1 (h.2 e he) x)).filter_mono (nhdsNE_le_cofinite (a := (0:ℝ)))] with t ht
    rwa [line_eval] at ht
  have ht := (continuous_hankel.tendsto (along P e x, along (dir w P) e x)).comp
    ((hc P).prodMk_nhds (hc (dir w P)))
  refine ge_of_tendsto ht (hn.mono fun t ht => ?_)
  simp only [Function.comp_apply]
  rw [← coeff_along, ← coeff_along]
  refine hankel_nonneg (h.resolves hd he hw _) ?_
  rwa [Polynomial.coeff_zero_eq_eval_zero, line_zero]

theorem apply_replicate (e : Axis J N → ℝ) (n : ℕ) (k : List (Axis J N → ℝ)) :
    applyList (List.replicate n e ++ k) P = (dir e)^[n] (applyList k P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, applyList, ih, Function.iterate_succ_apply']

/-- The Taylor coefficients of a reading in the direction `e` at the source `v`. -/
def source (H : (J → Spin N) → ℝ) (i : Fin N) (v e : Axis J N → ℝ) (k : List (Axis J N → ℝ))
    (n : ℕ) : ℝ := reading H i [] v (List.replicate n e ++ k) / n.factorial

theorem square_scale (r : ℝ) (c : ℕ → ℝ) : square (fun n => r * c n) = r ^ 2 * square c := by
  simp only [square]
  ring

theorem hankel_scale (r s : ℝ) (c d : ℕ → ℝ) :
    hankel (fun n => r * c n) (fun n => s * d n) = r ^ 2 * s ^ 2 * hankel c d := by
  simp only [hankel]
  ring

section
variable [Nonempty J] (h : Admits i H) (hv : v none = 0)
include h hv

theorem source_future (he : e ∈ future J i) (hw : w ∈ future J i)
    (hk : ∀ u ∈ k, u ∈ future J i) :
    0 ≤ square (source H i v e k) ∧ 0 ≤ hankel (source H i v e k) (source H i v e (w :: k)) := by
  obtain ⟨hH, x, P, M, r, hx, hs, hr⟩ := h
  set c := Real.exp r * partition H
  have hc : 0 < c := mul_pos (Real.exp_pos _) (LeeYang.partition_pos hH)
  have hL (j : List (Axis J N → ℝ)) (hj : ∀ u ∈ j, u ∈ future J i) :
      Tendsto (fun m => along (applyList j (P m)) e (x + v)) atTop
        (𝓝 fun n => c * source H i v e j n) := by
    refine tendsto_pi_nhds.mpr fun n => ?_
    have hh := limit (l := []) (k := List.replicate n e ++ j) hH hv hx hr (by simp) fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · rw [(List.mem_replicate.mp h).2]
        exact he.1
      · exact (hj u h).1
    simp only [apply_replicate, tilts, List.foldr_nil] at hh
    simp only [source, mul_div_assoc']
    exact hh.div_const _
  have hst : ∀ᶠ m in atTop, 0 < level J m - k.length ∧
      StableAt i (level J m - k.length) (applyList k (P m)) := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_level J).eventually_ge_atTop (k.length + 1)]
      with m hm hd
    exact ⟨by omega, (StableAt.walk (show StableAt i (level J m) (P m) from hs m hm) he (x + v) hk
      (by omega)).1⟩
  constructor
  · have ht := ge_of_tendsto ((continuous_square.tendsto _).comp (hL k hk))
      (hst.mono fun m hm => square_along hm.2 he _)
    rw [square_scale] at ht
    exact nonneg_of_mul_nonneg_right ht (by positivity)
  · have ht := ge_of_tendsto ((continuous_hankel.tendsto _).comp
      ((hL k hk).prodMk_nhds (hL (w :: k) (List.forall_mem_cons.mpr ⟨hw, hk⟩))))
      (hst.mono fun m hm => hankel_along hm.2 hm.1 he hw _)
    rw [hankel_scale] at ht
    exact nonneg_of_mul_nonneg_right ht (by positivity)

/-- The two inequalities for causal directions and insertions. -/
theorem source_causal (he : e ∈ causal J i) (hw : w ∈ causal J i)
    (hk : ∀ u ∈ k, u ∈ causal J i) :
    0 ≤ square (source H i v e k) ∧ 0 ≤ hankel (source H i v e k) (source H i v e (w :: k)) := by
  let u := beam (fun _ : J => 1) i
  have hu : u ∈ future J i := future_beam i (fun _ => one_pos)
  have ht (j : List (Axis J N → ℝ)) :
      Tendsto (fun s => source H i v (adjust u s e) (j.map (adjust u s))) (𝓝[>] (0:ℝ))
        (𝓝 (source H i v e j)) := by
    refine tendsto_pi_nhds.mpr fun n => ?_
    have hh := (reading_adjust h.1 i u v [] (List.replicate n e ++ j)).div_const (n.factorial : ℝ)
    simpa only [source, List.map_append, List.map_replicate, List.map_nil] using hh
  have hm {s : ℝ} (hs : 0 < s) (a : Axis J N → ℝ) (ha : a ∈ causal J i) : adjust u s a ∈ future J i :=
    causal_add_future ha (future_smul hu hs)
  have hf : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ square (source H i v (adjust u s e) (k.map (adjust u s))) ∧
      0 ≤ hankel (source H i v (adjust u s e) (k.map (adjust u s)))
        (source H i v (adjust u s e) ((w :: k).map (adjust u s))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine source_future h hv (hm hs e he) (hm hs w hw) fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hm hs b (hk b hb)
  exact ⟨ge_of_tendsto ((continuous_square.tendsto _).comp (ht k)) (hf.mono fun _ h => h.1),
    ge_of_tendsto ((continuous_hankel.tendsto _).comp ((ht k).prodMk_nhds (ht (w :: k))))
      (hf.mono fun _ h => h.2)⟩

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
