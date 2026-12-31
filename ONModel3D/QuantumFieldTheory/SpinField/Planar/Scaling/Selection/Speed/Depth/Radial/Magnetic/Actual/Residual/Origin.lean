module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply the same comparison at all points of a logarithmic
interval, including shifts chosen only after the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Finset Reference Meet
open Chain.Scale.Report (gap distance strong)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp log)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a w : ℕ → ℝ} {m b k : ℕ} {K : Channel b A} {v : Letters A}
    {p q : ℕ → ℤ → Letters A} {D : Detector A X} {κ r L : ℝ}

open Chain.Scale.Report
open Chain.Scale.Report.Gain (price signal)
open Chain.Scale.Report.Gain.Variation (shifted)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed Comparison stageLayers)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Update (Layers)

variable {F G : ℕ → ℤ → Layers A} {γ C₀ : ℝ}

set_option maxHeartbeats 800000 in
theorem initial (h : Linked l w m K v κ D p q) (hk : 2 ≤ k)
    (hc : Comparison γ C₀ k l w m D p q F G) (hL : 0 < L) :
    ∃ d > (0:ℝ), ∃ u : ℕ, ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ i : ℤ,
      (i.natAbs:ℝ) ≤ L * window (size D p q w m) s →
      ∀ hh : Homogeneous (q s i), let a := size D p q w m s
      Estimate hh k d (a^(-(u:ℝ))) d (2*C*a^((1:ℝ)/4))
        (Chain.Scale.Report.Gain.Carrier.Relative.variation (p s i) (q s i) (F s i) (G s i)) := by
  obtain ⟨T,_,hT⟩ := sample h hL
  obtain ⟨d,hd,D₀,_,u,J,B,hc⟩ := hc 1 one_pos 1 one_pos
  let B' := max 1 B
  have hB : 0 < B' := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨t,ht⟩ := control h (by omega : 2 ≤ 2*(J+1)) hL hB T
  obtain ⟨C,hC,hc⟩ := hc (1/2) (by constructor <;> norm_num)
    (J+1) (Nat.le_succ _) B' (le_max_right _ _) t T 0 1 one_pos
  refine ⟨d,hd,u,C,hC,?_⟩
  filter_upwards [hT _ hc,ht,h.positive.pos,h.positive.zero.eventually_le_const one_pos]
    with s hs ht ha ha' i hi hh a
  obtain ⟨hi',hc'⟩ := hs i hi
  let z : Gain.Test w T := (⟨s,i,hi'⟩,√a)
  obtain ⟨hz,hz',hctrl⟩ := ht i hi hi'
  let y := Gain.price D p q z ^ ((1:ℝ)/2)
  have hp : 0 < Gain.price D p q z := ha.trans_le hz
  have hy : 0 < y := Real.rpow_pos_of_pos hp _
  have hy' : y ≤ 1 := Real.rpow_le_one hp.le
    (hz'.trans (Real.rpow_le_one ha.le ha' (by norm_num))) (by norm_num)
  have hl : 1 ≤ 1-log y := by linarith only [Real.log_nonpos hy.le hy']
  have hr : ((1:ℕ):ℝ) ≤ max C₀ 1*(1-log y) := by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hl
  obtain ⟨_,_,hrep⟩ := (hc' hctrl).1 1 hr 0
    (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hl)
  obtain ⟨_,H,hH,hmod,hB⟩ := hrep 0 one_pos
  simp only [shifted,stageLayers,Nat.cast_zero,add_zero,Int.natAbs_zero,mul_zero,Real.exp_zero,
    mul_one] at hH hmod hB
  exact estimate hh (by omega) hd ha ha' hz hz' hC (P := ‖Gain.signal D p q z‖)
    (le_add_of_nonneg_right (sq_nonneg _)) ⟨H,hH,hmod,hB⟩

theorem origin (h : Linked l w m K v κ D p q) (hk : 2 ≤ k)
    (hc : Comparison γ C₀ k l w m D p q F G) (hL : 0 < L) :
    ∃ c > (0:ℝ), ∃ d > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in l, ∀ i : ℤ,
      (i.natAbs:ℝ) ≤ L * window (size D p q w m) s →
      ∀ hh : Homogeneous (q s i), let a := size D p q w m s
      Rep hh k c (a^((1:ℝ)/8)) d (a^(-(u:ℝ)))
        (summed (q s i) (Chain.Scale.Report.Gain.Carrier.Relative.variation (p s i) (q s i) (F s i) (G s i))) := by
  obtain ⟨d,hd,u,C,_,he⟩ := initial h hk hc hL
  obtain ⟨c,hc',M,_,hs⟩ := smooth hd (show (1:ℝ)/6 < 1/5 by norm_num) (u:ℝ)
  refine ⟨c,hc',d,hd,u+1,?_⟩
  have ha := h.positive
  have hu : -((u+1:ℕ):ℝ) < -(u:ℝ) := by push_cast; linarith only
  filter_upwards [he,ha.pos,ha.zero.eventually_le_const one_pos,
    absorb ha (by norm_num : (1:ℝ)/5 < 1/4) (2*C),
    absorb ha (by norm_num : (1:ℝ)/8 < 1/6) M,absorb ha hu 27]
    with s he hp hu hb hM hv i hi hh a
  obtain ⟨H,hH,hl,hshift⟩ := he i hi hh
  refine ⟨H,(hs hp hu hH ?_).mono le_rfl le_rfl hM,hshift.mono le_rfl le_rfl hv⟩
  exact fun n => (hl n).trans (hb.trans (le_mul_of_one_le_left (by positivity) one_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
