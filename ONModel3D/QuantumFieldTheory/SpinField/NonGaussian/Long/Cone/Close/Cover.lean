module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Plateau
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Freeze the centre of a potential on small cells of terminal points. The error on each cell is a small multiple of one fixed window, including near the boundary of the support, because the difference is bounded both by its modulus of continuity and by the envelope itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Set Metric
open Kernel (Space)
open State (Window plateau)

variable {f w : Space → ℝ} {κ : ℝ} {n : ℕ}

/-- The mark centred at b, with the terminal weight distributed over the marks. -/
def centred (g w : Space → ℝ) (b x : Space) : ℝ := g b * w (x-b)

/-- A finite partition of the terminal points and frozen marks. -/
structure Cells (f w g N : Space → ℝ) (n : ℕ) (κ : ℝ) (T : Finset Space)
    (χ : Space → Space → ℝ) : Prop where
  root : ∀ b, 0 ≤ g b ∧ g b ^ (n+1) = f b
  mark : ∀ c ∈ T, Window (centred g w c) 7
  major : Window N 7
  below : ∀ b x, 0 ≤ centred g w b x ∧ centred g w b x ≤ N x
  close : ∀ c ∈ T, ∀ b, χ c b ≠ 0 → ∀ x, |centred g w b x - centred g w c x| ≤ κ * N x
  part : ∀ c ∈ T, Window (χ c) 7
  sum : ∀ b, g b ≠ 0 → ∑ c ∈ T, χ c b = 1
  total : ∀ b, ∑ c ∈ T, χ c b ≤ plateau 6 b

theorem Window.edge {r : ℝ} (h : Window f r) {x : Space} (hr : 0 < r) (hx : r ≤ ‖x‖) : f x = 0 := by
  rcases hx.eq_or_lt with he | hl
  · have hp : 0 < ‖x‖ := hr.trans_le hx
    have ht : Filter.Tendsto (fun s : ℝ => f (s • x)) (nhdsWithin 1 (Ioi 1)) (nhds (f x)) := by
      have hc : ContinuousAt (fun s : ℝ => f (s • x)) 1 :=
        (h.continuous.comp (continuous_id.smul continuous_const)).continuousAt
      simpa only [ContinuousAt,one_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine (h.outside _ ?_).symm
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans (le_of_lt hs)),he]
    exact lt_mul_of_one_lt_left hp hs
  · exact h.outside x hl

/-- The envelope of all centred marks. -/
def envelope (g w : Space → ℝ) (x : Space) : ℝ :=
  sSup ((fun b => centred g w b x) '' closedBall 0 5)

variable {g : Space → ℝ}

theorem centred_continuous (hg : Continuous g) (hw : Continuous w) :
    Continuous fun p : Space × Space => centred g w p.1 p.2 :=
  (hg.comp continuous_fst).mul (hw.comp (continuous_snd.sub continuous_fst))

theorem envelope_continuous (hg : Continuous g) (hw : Continuous w) :
    Continuous (envelope g w) :=
  (isCompact_closedBall (0:Space) 5).continuous_sSup
    (f := fun x b => centred g w b x) ((centred_continuous hg hw).comp continuous_swap)

theorem centred_zero (hg : ∀ b, 5 ≤ ‖b‖ → g b = 0) (hw : Window w 2) {b x : Space}
    (h : 5 ≤ ‖b‖ ∨ 7 ≤ ‖x‖) : centred g w b x = 0 := by
  by_cases hb : 5 ≤ ‖b‖
  · rw [centred,hg b hb,zero_mul]
  · have hx := h.resolve_left hb
    rw [centred,Window.edge hw (by norm_num) (by linarith [norm_sub_norm_le x b,not_le.mp hb]),mul_zero]

theorem centred_le (hg : Continuous g) (h₀ : ∀ b, 0 ≤ g b) (hz : ∀ b, 5 ≤ ‖b‖ → g b = 0)
    (hw : Window w 2) (b x : Space) :
    0 ≤ centred g w b x ∧ centred g w b x ≤ envelope g w x := by
  have hn (b : Space) : 0 ≤ centred g w b x := mul_nonneg (h₀ b) (hw.nonneg _)
  have hb : BddAbove ((fun b => centred g w b x) '' closedBall 0 5) :=
    ((isCompact_closedBall _ _).image ((centred_continuous hg hw.continuous).comp
      (continuous_id.prodMk continuous_const))).bddAbove
  refine ⟨hn b,?_⟩
  by_cases h : ‖b‖ ≤ 5
  · exact le_csSup hb ⟨b,mem_closedBall_zero_iff.mpr h,rfl⟩
  · rw [centred_zero hz hw (.inl (not_le.mp h).le)]
    exact (hn 0).trans (le_csSup hb ⟨0,mem_closedBall_self (by norm_num),rfl⟩)

theorem envelope_zero (hz : ∀ b, 5 ≤ ‖b‖ → g b = 0) (hw : Window w 2) {x : Space}
    (hx : 7 ≤ ‖x‖) : envelope g w x = 0 := by
  rw [envelope,show (fun b => centred g w b x) = fun _ => 0 from
    funext fun b => centred_zero hz hw (.inr hx)]
  rw [Set.Nonempty.image_const ⟨0,mem_closedBall_self (by norm_num)⟩]
  exact csSup_singleton 0

/-- The envelope together with its square root. -/
def bound (g w : Space → ℝ) (x : Space) : ℝ := envelope g w x + Real.sqrt (envelope g w x)

theorem bound_window (hg : Continuous g) (h₀ : ∀ b, 0 ≤ g b) (hz : ∀ b, 5 ≤ ‖b‖ → g b = 0)
    (hw : Window w 2) : Window (bound g w) 7 := by
  have hc := envelope_continuous hg hw.continuous
  refine ⟨hc.add hc.sqrt,fun x => ?_,fun x hx => ?_⟩
  · exact add_nonneg ((centred_le hg h₀ hz hw 0 x).1.trans (centred_le hg h₀ hz hw 0 x).2)
      (Real.sqrt_nonneg _)
  · rw [bound,envelope_zero hz hw hx.le,Real.sqrt_zero,add_zero]

/-- The modulus of continuity against the envelope. -/
theorem centred_close (hg : Continuous g) (h₀ : ∀ b, 0 ≤ g b) (hz : ∀ b, 5 ≤ ‖b‖ → g b = 0)
    (hw : Window w 2) (hκ : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧ ∀ b c : Space, ‖b-c‖ < δ → ∀ x,
      |centred g w b x - centred g w c x| ≤ κ * bound g w x := by
  have hc := centred_continuous hg hw.continuous
  have hs : HasCompactSupport fun p : Space × Space => centred g w p.1 p.2 := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0:Space) 5).prod
      (isCompact_closedBall (0:Space) 7)) fun p hp => centred_zero hz hw ?_
    rw [mem_prod,mem_closedBall_zero_iff,mem_closedBall_zero_iff,not_and_or,not_le,not_le] at hp
    exact hp.imp le_of_lt le_of_lt
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hc)
    (κ^2) (by positivity)
  refine ⟨δ,hδ,fun b c hb x => ?_⟩
  have h₁ : |centred g w b x - centred g w c x| ≤ κ^2 := by
    refine (h (a := (b,x)) (b := (c,x)) ?_).le
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm]
    exact hb
  obtain ⟨h₂,h₃⟩ := centred_le hg h₀ hz hw b x
  obtain ⟨h₄,h₅⟩ := centred_le hg h₀ hz hw c x
  have hM := h₂.trans h₃
  have h₆ : |centred g w b x - centred g w c x| ≤ envelope g w x :=
    abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have h₇ : |centred g w b x - centred g w c x| ≤ κ * Real.sqrt (envelope g w x) := by
    refine Real.abs_le_sqrt (y := κ^2 * envelope g w x) ?_ |>.trans_eq ?_
    · rw [← sq_abs,sq]
      exact mul_le_mul h₁ h₆ (abs_nonneg _) (by positivity)
    · rw [Real.sqrt_mul (sq_nonneg κ),Real.sqrt_sq hκ.le]
  refine h₇.trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
  exact le_add_of_nonneg_left hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
