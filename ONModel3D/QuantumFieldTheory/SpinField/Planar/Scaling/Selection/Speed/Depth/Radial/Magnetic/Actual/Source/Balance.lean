module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Coarse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The clipping height may depend on the lag in the estimate because
the actual sequence was fixed before clipping. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open MeasureTheory Reference
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier.Spin
open Recovery.Letter (Word)

theorem balance {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (W : ℝ) :
    ∃ γ > (0:ℝ), γ*ρ ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ N : ℕ, W ≤ γ*ρ*γ^N := by
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (one_lt_inv₀ hρ.1 |>.mpr hρ.2)
  have hγ₀ := zero_lt_one.trans hγ
  have hτ := mul_pos hγ₀ hρ.1
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (W/(γ*ρ)) hγ
  rw [← one_div] at hγ'
  exact ⟨γ,hγ₀,⟨hτ,(lt_div_iff₀ hρ.1).mp hγ'⟩,N,
    (div_le_iff₀' hτ).mp hN.le⟩

theorem balance_bound {γ ρ W e A B P T d : ℝ} {N l : ℕ} (hγ : 0 < γ)
    (hW : 0 ≤ W) (hw : W ≤ γ*ρ*γ^N) (he : 0 < e) (hB : 0 < B)
    (hP : 1 ≤ P) (hd : 0 < d) (hT : B ≤ T) :
    A*P*d*(2*(e*γ^l))*ρ^l+B*W^l*(d*(2*(e/(γ^N)^l))) ≤
      (2*(A+T))*P*d*e*(γ*ρ)^l := by
  have h₁ : W^l/(γ^N)^l ≤ (γ*ρ)^l := by
    rw [div_le_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ hW hw l
  have h₂ : B ≤ T*P := hT.trans (le_mul_of_one_le_right (hB.le.trans hT) hP)
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (hB.le.trans h₂)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2*d*e by positivity)
  calc
    _ = A*P*d*(2*(e*γ^l))*ρ^l+B*(W^l/(γ^N)^l)*(2*d*e) := by ring
    _ ≤ A*P*d*(2*(e*γ^l))*ρ^l+T*P*(γ*ρ)^l*(2*d*e) := add_le_add le_rfl h₄
    _ = _ := by rw [mul_pow]; ring

theorem cut_rest {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {r k N : ℕ} {f : Word A r → ℝ} {γ e : ℝ} (hγ : 0 < γ) (he : 0 < e)
    (hk : 0 < k) (hz : wordMean p r f = 0)
    (hf : lpNorm ((Hilbert.tests p).expand (box r) f) ((N+1)*k:ℕ) p.toMeasure ≤ e) (l : ℕ) :
    lpNorm ((Hilbert.tests p).expand (box r) (f-bounded p (e*γ^l) f)) k p.toMeasure ≤
      2*(e/(γ^N)^l) := by
  refine (rest_moment (Y := e*γ^l) (by positivity) hz hk N).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg hf (N+1))
    (by positivity : 0 ≤ (e*γ^l)^N)).trans_eq ?_
  rw [pow_succ,mul_pow,← pow_mul,Nat.mul_comm l N,pow_mul]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
