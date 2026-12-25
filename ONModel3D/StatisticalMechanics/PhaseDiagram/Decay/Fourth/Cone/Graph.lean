module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Rayleigh

/-! Causal directions with one longitudinal and one transverse window on a finite
ferromagnetic graph, continuity/cone-source.md. The moments along such a direction
are the coefficients of a limit of real-rooted polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open Filter MeasureTheory MvPolynomial
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang (splitClosure coeff_line reads_power)
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {i j : Fin N} {f g : I → ℝ}

/-- The direction with the window `f` in the component `i` and `g` in `j`. -/
def direct (i j : Fin N) (f g : I → ℝ) : Axis I N → ℝ := beam f i + beam g j

omit [Fintype I] in
theorem direct_none (i j : Fin N) (f g : I → ℝ) : direct i j f g none = 0 := by simp [direct]

omit [Fintype I] in
theorem direct_causal (hij : i ≠ j) (h : ∀ x, |g x| ≤ f x) : direct i j f g ∈ causal I i := by
  refine ⟨direct_none i j f g,fun x => ?_⟩
  have hi : direct i j f g (some (x,i)) = f x := by simp [direct,beam_some,hij]
  have hs : ∑ k ∈ Finset.univ.erase i, (direct i j f g (some (x,k)))^2 = (g x)^2 := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)]
    · simp [direct,beam_some,hij.symm]
    · intro k hk hkj
      simp [direct,beam_some,(Finset.mem_erase.mp hk).1,hkj]
  rw [hi,hs]
  exact ⟨(abs_nonneg _).trans (h x),(sq_abs (g x)).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (h x) 2)⟩

theorem signal_direct (hij : i ≠ j) (f g : I → ℝ) (σ : I → Spin N) :
    signal i (direct i j f g) σ =
      -Complex.I * (projection f i σ : ℂ) + (projection g j σ : ℂ) := by
  rw [direct,signal_add,signal_projection,signal_projection,phase,phase,ite_eq_left rfl,
    ite_eq_right hij.symm,one_mul]

/-- Real roots along every causal direction. -/
theorem splits_causal {P : ℕ → MvPolynomial (Axis I N) ℝ} (hs : Stable i P)
    {v : Axis I N → ℝ} (hv : v ∈ causal I i) (x : Axis I N → ℝ) {m : ℕ} (hm : 0 < m) :
    (affineLineRestriction x v (P m)).Splits := by
  let w := beam (fun _ : I => 1) i
  have hw : w ∈ future I i := future_beam i (fun _ => zero_lt_one)
  obtain ⟨hd,hp⟩ := hs m hm
  refine splits_of_tendsto (l := 𝓝[>] (0:ℝ)) (d := level I m)
    (P := fun t => affineLineRestriction x (v + t • w) (P m))
    (.of_forall fun _ => hd.natDegree_affineLineRestriction_le _ _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hp _ (causal_add_future hv (future_smul hw ht))).2 x
  intro t
  have hc : Continuous (fun s : ℝ => eval (x + t • (v + s • w)) (P m)) :=
    (P m).continuous_eval.comp (show Continuous (fun s : ℝ => x + t • (v + s • w))
      from by fun_prop)
  simp only [line_eval]
  simpa only [zero_smul,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The moments along a causal direction. -/
theorem coefficient_mem {H : (I → Spin N) → ℝ} (h : Admits i H) {v : Axis I N → ℝ}
    (hv : v ∈ causal I i) :
    (fun n => mean H (fun σ => (signal i v σ ^ n).re) / n.factorial) ∈ splitClosure := by
  obtain ⟨hc,x,P,M,r,_,hs,hr⟩ := h
  let K := fun σ => H σ + r
  have hpos : partition K ≠ 0 := (StatisticalMechanics.LeeYang.partition_pos (hc.add_const r)).ne'
  have ht (n : ℕ) : Tendsto (fun k => eval x ((dir v)^[n] (P k))) atTop
      (𝓝 (∫ σ, (signal i v σ ^ n).re * Real.exp (K σ) ∂prior I N)) := by
    obtain ⟨_,hB⟩ := reads_power hr hv.1 n
    have hb := (Complex.continuous_re.tendsto _).comp hB.tendsto
    simp only [Function.comp_def,Complex.ofReal_re] at hb
    refine hb.trans (le_of_eq (congrArg 𝓝 ?_))
    have hi := integral_re (hB.1.integrable_of_hasCompactSupport (μ := prior I N)
      (.of_compactSpace _))
    simp only [RCLike.re_to_complex] at hi
    rw [← hi]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [mul_comm (signal i v σ ^ n),Complex.re_ofReal_mul,mul_comm]
  have h0 : Tendsto (fun k => eval x (P k)) atTop (𝓝 (partition K)) := by
    simpa [partition] using ht 0
  let p (k : ℕ) := Polynomial.C (eval x (P k))⁻¹ * affineLineRestriction x v (P k)
  refine isClosed_closure.mem_of_tendsto (f := fun k => (p k).coeff) (b := atTop)
    (tendsto_pi_nhds.mpr fun n => ?_) ?_
  · rw [← mean_add_const H _ r,mean]
    refine (((ht n).div h0 hpos).div_const (n.factorial:ℝ)).congr fun k => ?_
    simp only [p,Pi.div_apply]
    rw [Polynomial.coeff_C_mul,← coeff_line]
    field_simp
  · filter_upwards [eventually_gt_atTop 0,h0.eventually_ne hpos] with k hk hn
    refine subset_closure ⟨p k,(splits_causal hs hv x hk).C_mul _,?_,rfl⟩
    rw [Polynomial.eval_mul,Polynomial.eval_C,line_zero,inv_mul_cancel₀ hn]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
