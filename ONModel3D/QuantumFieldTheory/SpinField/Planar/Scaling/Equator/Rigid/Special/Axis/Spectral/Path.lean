module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Convergence

/-! # Continuity of uniformly decaying profiles -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {k : ℕ}

open Filter
open scoped Topology

theorem envelope (F : ℝ → ℂ) {C : ℝ} (k : ℕ)
    (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^k) {x : ℝ} (hx : 0 < x) :
    ‖F (Real.log x)‖ ≤ C*tail k x := by
  rw [tail,← div_eq_mul_one_div]
  simpa only [Real.exp_log hx] using hb (Real.log x)

theorem spectral_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hq : 0 < q) (hk : q < 2*(k:ℝ)) {F : ι → ℝ → ℂ} {G : ℝ → ℂ} (C : ℝ)
    (hF : ∀ᶠ i in l, Continuous (F i) ∧
      ∀ s, ‖F i s‖ ≤ C/(1+Real.exp s)^k)
    (hG : Continuous G) (hb : ∀ s, ‖G s‖ ≤ C/(1+Real.exp s)^k)
    (ht : ∀ s, Tendsto (fun i => F i s) l (𝓝 (G s))) :
    Tendsto (fun i => spectral q (F i) 0) l (𝓝 (spectral q G 0)) := by
  refine Plane.tendsto (f := fun i x => F i (0+Real.log x))
    (hF.mono fun i hi => log_apply hq hk _ hi.1 hi.2 0)
    (log_apply hq hk G hG hb 0) (((tail_mem hq hk).const_mul (2*C)).integrable_sq)
    ?_ (.of_forall fun x => ht _)
  filter_upwards [hF] with i hi
  filter_upwards [positive q] with x hx
  simp only [zero_add]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
    (add_le_add (envelope _ k hi.2 hx) (envelope _ k hb hx) |>.trans_eq ?_)) 2
  rw [two_mul,add_mul]

theorem spectral_continuous (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F : ℝ → ℝ → ℂ)
    (C : ℝ) (_hC : 0 ≤ C) (u : ℝ)
    (h : ∃ r > (0:ℝ), ∀ t, |t-u| < r → Continuous (F t) ∧
      ∀ s, ‖F t s‖ ≤ C/(1+Real.exp s)^k ∧ ContinuousAt (fun z => F z s) u) :
    ContinuousAt (fun z => spectral q (F z) 0) u := by
  obtain ⟨r,hr,h⟩ := h
  have hu := h u (by simpa using hr)
  refine spectral_tendsto hq hk C ?_ hu.1 (fun s => (hu.2 s).1) (fun s => (hu.2 s).2)
  filter_upwards [Metric.ball_mem_nhds u hr] with t ht
  have hw := h t (by rwa [← Real.dist_eq])
  exact ⟨hw.1,fun s => (hw.2 s).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
