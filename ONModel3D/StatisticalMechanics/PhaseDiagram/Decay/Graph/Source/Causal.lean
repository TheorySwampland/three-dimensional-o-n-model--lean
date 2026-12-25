module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Tag

/-! The stability of the source function for all causal directions, including the null
directions of the planar charges, continuity/cone-source.md. A small common field makes
all directions strictly causal and is then removed by Hurwitz' theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter MeasureTheory Metric
open scoped Topology
open StatisticalMechanics.LeeYang
open Product (continuous_slopes_adjust)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (continuous_signal_adjust
  continuous_tags_adjust)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (adjust)

variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {v w e u : Axis I N → ℝ}
  {l : List (ℝ × (Axis I N → ℝ))} {k : List (Axis I N → ℝ)} {H : (I → Spin N) → ℝ} {y s t : ℂ}

/-- The source function with all directions moved by a multiple of `u`. -/
def perturbed (H : (I → Spin N) → ℝ) (i : Fin N) (l : List (ℝ × (Axis I N → ℝ)))
    (k : List (Axis I N → ℝ)) (v w : Axis I N → ℝ) (y : ℂ) (e u : Axis I N → ℝ) (r : ℝ) (t : ℂ) :
    ℂ :=
  source H i (l.map fun q => (q.1, adjust u r q.2)) (k.map (adjust u r)) v (adjust u r w) y
    (adjust u r e) t

theorem perturbed_zero (t : ℂ) : perturbed H i l k v w y e u 0 t = source H i l k v w y e t := by
  have h0 : adjust u 0 = id := funext fun a => by simp [adjust]
  simp [perturbed, h0]

theorem continuous_perturbed (hH : Continuous H) :
    Continuous fun p : ℝ × ℂ => perturbed H i l k v w y e u p.1 p.2 := by
  let π (p : (ℝ × ℂ) × (I → Spin N)) : ℝ × (I → Spin N) := (p.1.1, p.2)
  have hπ : Continuous π := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h1 := Continuous.comp (g := fun p : ℝ × (I → Spin N) => signal i (adjust u p.1 e) p.2)
    (continuous_signal_adjust i u e) hπ
  have h2 := Continuous.comp (g := fun p : ℝ × (I → Spin N) => signal i (adjust u p.1 w) p.2)
    (continuous_signal_adjust i u w) hπ
  have h3 := Continuous.comp (g := fun p : ℝ × (I → Spin N) =>
    Product.slopes i (l.map fun q => (q.1, adjust u p.1 q.2)) p.2)
    (continuous_slopes_adjust i u l) hπ
  have h4 := Continuous.comp (g := fun p : ℝ × (I → Spin N) =>
    QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.tags i
      (k.map (adjust u p.1)) p.2) (continuous_tags_adjust i u k) hπ
  have h5 : Continuous fun p : (ℝ × ℂ) × (I → Spin N) => signal i v p.2 :=
    (continuous_signal i v).comp continuous_snd
  have h6 : Continuous fun p : (ℝ × ℂ) × (I → Spin N) => (Real.exp (H p.2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hH.comp continuous_snd))
  have hc : Continuous fun p : (ℝ × ℂ) × (I → Spin N) =>
      Complex.exp (p.1.2 * signal i (adjust u p.1.1 e) p.2) *
        ((1 + y * signal i (adjust u p.1.1 w) p.2) *
          (weight i (l.map fun q => (q.1, adjust u p.1.1 q.2)) (k.map (adjust u p.1.1)) v p.2 *
            (Real.exp (H p.2) : ℂ))) := by
    exact ((continuous_snd.comp continuous_fst).mul h1).cexp.mul
      ((continuous_const.add (continuous_const.mul h2)).mul ((h5.cexp.mul (h4.mul h3)).mul h6))
  have hi := continuous_parametric_integral_of_continuous (μ := prior I N)
    (f := fun (p : ℝ × ℂ) σ => Complex.exp (p.2 * signal i (adjust u p.1 e) σ) *
        ((1 + y * signal i (adjust u p.1 w) σ) *
          (weight i (l.map fun q => (q.1, adjust u p.1 q.2)) (k.map (adjust u p.1)) v σ *
            (Real.exp (H σ) : ℂ)))) hc isCompact_univ
  simp only [Measure.restrict_univ] at hi
  exact hi

/-- The source function has no zero in the upper half plane, unless it vanishes identically. -/
theorem source_ne_zero (h : Admits i H) [Nonempty I] (hv : v none = 0) (hw : w ∈ causal I i)
    (he : e ∈ causal I i) (hl : ∀ p ∈ l, p.2 ∈ causal I i) (hk : ∀ u ∈ k, u ∈ causal I i)
    (hy : 0 < y.im ∨ y = 0) (hs : source H i l k v w y e s ≠ 0) (ht : 0 < t.im) :
    source H i l k v w y e t ≠ 0 := by
  let u := beam (fun _ : I => 1) i
  have hu : u ∈ future I i := future_beam i (fun _ => one_pos)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := Nat.one_div_pos_of_nat
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := continuous_perturbed (i := i) (l := l) (k := k) (v := v) (w := w) (y := y) (e := e)
    (u := u) h.1
  have hf : perturbed H i l k v w y e u 0 = source H i l k v w y e := funext fun t => perturbed_zero t
  have ha : Tendsto (fun n => perturbed H i l k v w y e u (r n) s) atTop
      (𝓝 (source H i l k v w y e s)) := by
    rw [← perturbed_zero (u := u) s]
    exact ((hc.comp (continuous_id.prodMk continuous_const)).tendsto 0).comp hr0
  have hm (n : ℕ) (a : Axis I N → ℝ) (ha : a ∈ causal I i) : adjust u (r n) a ∈ future I i :=
    causal_add_future ha (future_smul hu (hr n))
  have hun (ρ : ℝ) : TendstoUniformlyOn (fun n => perturbed H i l k v w y e u (r n))
      (source H i l k v w y e) atTop (closedBall 0 ρ) := hf ▸ uniform_zero hc hr0 ρ
  refine limit_ne_zero (U := {t : ℂ | 0 < t.im})
    (isOpen_lt continuous_const Complex.continuous_im) (fun n => ?_) (fun ρ _ => hun ρ) ?_ hs ht
  · exact differentiable_integral (continuous_signal i _)
      ((continuous_const.add (continuous_const.mul (continuous_signal i _))).mul
        ((continuous_weight i _ _ v).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp h.1))))
  · filter_upwards [ha.eventually_ne hs] with n hn t ht
    refine source_future h hv (hm n w hw) (hm n e he) (fun p hp => ?_) (fun a ha => ?_) hy hn ht
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hm n _ (hl q hq)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hm n b (hk b hb)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
