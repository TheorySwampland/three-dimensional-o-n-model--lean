module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairRotation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap

/-! Control of a shrinking pair on each varying row. Factoring the trace
uses the translation symmetry and pair-mass bound at the same mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint clusterTensor translateTest translateTest_apply rotationTestCLM
    hasCompactSupport_rotationTestCLM)
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

variable {H ψ : Point 2 → ℂ} {f : Test 2 2} {s R : ℕ} {D : ℝ}

theorem Joint.trace_zero (h : Joint ν a M)
    (l : Fin 2 → Fin N) (hc : Continuous H) (hk : HasCompactSupport H)
    (hi : (∫ x, H x) = 0) (hψ : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ 1/2)
    (hψ' : ∀ x, ‖ψ x‖ ≤ 1) (hf : ∀ x, f x = H (x 0) * ψ (x 1-x 0)) :
    M 2 l f = 0 := by
  obtain ⟨g,hg⟩ := exists_grid_majorant hc hk
  have hg' := (tendsto_grid h.vanishing hc g hg).comp jointFilter_fst
  rw [hi] at hg'
  have hu := hg'.norm.const_mul 8
  rw [norm_zero,mul_zero] at hu
  refine tendsto_nhds_unique (h.tsum l f) (squeeze_zero_norm' ?_ hu)
  filter_upwards with p
  let b := a p.1
  change ‖∑' z, jointTerm (ν p.1) b l f z‖ ≤
    8 * ‖∑' x, b.val^3 • H (latticePoint b.val x)‖
  rw [pairMass_factor (h.rows p.1).reflected.stationary b l hψ hf,norm_mul]
  simp only [Complex.real_smul,tsum_mul_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg b.property.le 3),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pairMass_le (h.rows p.1).symmetric (h.rows p.1).reflected.stationary
    (h.rows p.1).positive b l hψ') (norm_nonneg _)

theorem Joint.traceCut_zero (h : Joint ν a M)
    (l : Fin 2 → Fin N) (hf : HasCompactSupport ⇑f)
    (hi : (∫ x, pairTrace f x) = 0) {s : ℕ} (hs' : 1 ≤ s) :
    M 2 l (traceCut s f hf) = 0 := by
  refine h.trace_zero l (pairTrace_smooth f).continuous (pairTrace_compact hf)
    hi ?_ (radialWindow_bound s) (traceCut_apply s hf)
  intro x hx
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs'
  exact (radialWindow_support hx).trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith))

theorem Joint.pairCut_trace_zero (h : Joint ν a M)
    (l : Fin 2 → Fin N) (hf : HasCompactSupport ⇑f)
    (hi : (∫ x, pairTrace f x) = 0) :
    Tendsto (fun s => M 2 l (pairCut s 0 1 f)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf (f.smooth ⊤) (by simp)
  obtain ⟨R,hR⟩ := hf.isBounded.exists_norm_le
  obtain ⟨C,_,hc⟩ := h.compact_control
    (isCompact_closedBall (0 : Config 2 2) (R+1))
  have hu : Tendsto (fun s : ℕ => C * ((K:ℝ) * (s+1:ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K:ℝ)).const_mul C
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop 1] with s hs'
  have hb := hc l (pairCut s 0 1 f - traceCut s f hf) ((K:ℝ) * (s+1:ℝ)⁻¹)
    (by positivity) (by
      intro x hx
      rw [Metric.mem_closedBall,dist_zero_right]
      by_cases hz : f x = 0
      · apply traceProduct_radius (s := s) (f := f) (fun y hy => hR _ (subset_tsupport f hy))
        intro hzero
        apply hx
        rw [sub_apply,pairCut_apply,hz,mul_zero,show traceCut s f hf x = 0 from hzero,sub_zero]
      · exact (hR x (subset_tsupport f hz)).trans (le_add_of_nonneg_right zero_le_one))
    (pairCut_traceCut_le s hf hK)
  rw [map_sub,h.traceCut_zero l hf hi hs',sub_zero] at hb
  exact hb

theorem Joint.pair_rotation (h : Joint ν a M)
    (l : Fin 2 → Fin N) (hf : HasCompactSupport ⇑f)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) :
    Tendsto (fun s => M 2 l (rotationTestCLM Q hQ (pairCut s 0 1 f)) -
      M 2 l (pairCut s 0 1 f)) atTop (𝓝 0) := by
  have hk : HasCompactSupport ⇑(rotationTestCLM Q hQ f - f) :=
    (hasCompactSupport_rotationTestCLM Q hQ hf).sub hf
  simpa only [pairCut_rotate,map_sub] using
    h.pairCut_trace_zero l hk (integral_pairTrace_rotation hf Q hQ hd)

theorem Joint.contact_bound (h : Joint ν a M)
    (hs : 16 ≤ s) (hf : NearPair s R D f) (l : Fin 2 → Fin N) (q : Fin n → Fin N)
    (g : Test 2 n) :
    ‖clusterGap M l q f g 0‖ ≤ 4 * Real.sqrt
      (contactConstant R D / s * Critical.wordSquare M q g) := by
  have hzero : translateTest (-0) g = g := by ext; simp
  have hj := (h.tendsto (2+n) (Fin.append l q) (clusterTensor f g 0)).sub
    ((h.tendsto 2 l f).mul (h.tendsto n q g))
  have ht := ((h.wordSquare q g).const_mul (contactConstant R D / s)).sqrt.const_mul 4
  apply le_of_tendsto_of_tendsto hj.norm ht
  have hs' : 0 < s := by omega
  filter_upwards [jointFilter_fst.eventually
    (Tendsto.eventually_le_const (by positivity : 0 < (s:ℝ)⁻¹) h.vanishing)] with p hsmall
  have hc := cross_le_variance (ν p.1) (continuous_word (ν p.1) (a p.1) p.2 l f)
    (continuous_word (ν p.1) (a p.1) p.2 q g)
  have hx := cross_word (ν p.1) (a p.1) p.2 l q f g 0
  rw [hzero] at hx
  rw [hx] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (hf.variance (h.rows p.1).reflected (h.rows p.1).positive (h.rows p.1).pressure
      (h.rows p.1).symmetric hs hsmall p.2 l)
      (meanSquare_nonneg _ _))) (by norm_num))

theorem Joint.contact_tendsto (h : Joint ν a M)
    {P : ℕ → Test 2 2} (hf : ∀ᶠ s in atTop, NearPair s R D (P s))
    (l : Fin 2 → Fin N) (q : Fin n → Fin N) (g : Test 2 n) :
    Tendsto (fun s => clusterGap M l q (P s) g 0) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := contactConstant R D)).div_atTop
    tendsto_natCast_atTop_atTop).mul_const (Critical.wordSquare M q g)
  have hu := ht.sqrt.const_mul 4
  rw [zero_mul,Real.sqrt_zero,mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop 16,hf] with s hs hfs
  exact h.contact_bound hs hfs l q g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
