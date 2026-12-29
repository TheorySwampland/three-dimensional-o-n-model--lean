module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Local

/-! Each aperture is an exact entry of a geometric progression whose initial
logarithm belongs to a fixed compact interval. The accumulated price up to
that entry controls the original aperture by positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

theorem partition (hβ : β ∈ Ioc (0:ℝ) (1/2000000)) :
    ∃ z ∈ Icc (log (1/2000000)-16) (log (1/2000000)), ∃ j : ℕ,
      Potential.opening z j = β ∧ 1 + log (((j+1:ℕ):ℝ)+1) ≤ 2*(1+|log β|) := by
  let a := log (1/2000000)
  let j := ⌊(a-log β)/16⌋₊
  have h₀ : 0 ≤ (a-log β)/16 := div_nonneg (sub_nonneg.mpr (log_le_log hβ.1 hβ.2))
    (by norm_num)
  have hj : (j:ℝ) ≤ (a-log β)/16 := Nat.floor_le h₀
  have hu : (a-log β)/16 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨log β+16*j,⟨by linarith only [hu],by linarith only [hj]⟩,j,?_,?_⟩
  · rw [Potential.opening,Window.aperture,add_sub_cancel_right,exp_log hβ.1]
  have ha : a ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  have hl := log_le_sub_one_of_pos (show 0 < ((j+1:ℕ):ℝ)+1 by positivity)
  rw [Nat.cast_add,Nat.cast_one] at hl ⊢
  linarith only [hl,hj,ha,neg_le_abs (log β),abs_nonneg (log β)]

theorem uniform_of_sum (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (h : ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ Icc (log (1/2000000)-16) (log (1/2000000)),
      ∀ m : ℕ, ∀ t : ℝ, (∫ s in Potential.band k,
        ∑ j ∈ Finset.range m, debit S (Potential.opening z j) (t+s)) ≤
          D * (1 + log ((m:ℝ)+1))) :
    ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ β ∈ Ioc (0:ℝ) (1/2000000), ∀ t : ℝ,
      (∫ s in Potential.band k, debit S β (t+s)) ≤ D*(1+|log β|) := by
  intro k
  obtain ⟨D,hD,hd⟩ := h k
  refine ⟨D*2,mul_nonneg hD zero_le_two,?_⟩
  intro β hβ t
  obtain ⟨z,hz,j,hj,hl⟩ := partition hβ
  have hi := integrable_finsetSum (Finset.range (j+1))
    (fun i _ => debit_integrable hs (Potential.opening z i) t k)
  have hu := hd z hz (j+1) t
  refine (integral_mono (debit_integrable hs β t k) hi ?_).trans
    (hu.trans ((mul_le_mul_of_nonneg_left hl hD).trans_eq (mul_assoc ..).symm))
  intro s
  rw [← hj]
  exact Finset.single_le_sum (f := fun i => debit S (Potential.opening z i) (t+s))
    (fun i _ => debit_nonneg hs hf he _ _) (Finset.mem_range.mpr (Nat.lt_succ_self j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
