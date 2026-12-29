module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Lateral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smoothed edge cost decays like the inverse square root of the
polygon resolution when both radial segments have enough length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Horizontal

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open Leakage (labels edge)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α w C D A H L : ℝ} {n : ℕ}

private theorem collect (ha : 0 < α) (ha' : α < 1/64) (hn : 2 ≤ n)
    (hw : w ∈ Ioc (0:ℝ) 1) (hL : log ((n:ℝ)*w*(1/12)) = L)
    (hl : 0 < L) (hh : 0 < H) (hh' : H ≤ L)
    (hw' : (n:ℝ)^(7/8:ℝ) ≤ (n:ℝ)*w)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 1 ≤ A) :
    (exp (α*L) * (32*A*((n:ℝ)^(1/4:ℝ)*(1+L))) +
      exp (α*H) * (H*(C*(n:ℝ)^(1/4:ℝ)*A)) + D) / ((n:ℝ)*w) ≤
        (17*(32+C)+D) * (n:ℝ)^(-(1/2):ℝ) * A := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hp := zero_lt_one.trans_le hn'
  have hA' := zero_le_one.trans hA
  have hm := radial_rate ha ha' hn hw hL hl
  have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 32*A)
  have h₂ := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh' ha.le))
    (mul_le_mul_of_nonneg_left (hh'.trans (le_add_of_nonneg_left zero_le_one))
      (rpow_nonneg hp.le (1/4:ℝ))) (by positivity) (exp_pos _).le) hm)
    (by positivity : 0 ≤ C*A)
  have h₃ := le_mul_of_one_le_right hD
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 3/8)) hA)
  refine (div_le_iff₀ (mul_pos hp hw.1)).mpr ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw' (by positivity))
  rw [show (17*(32+C)+D)*(n:ℝ)^(-(1/2):ℝ)*A*(n:ℝ)^(7/8:ℝ) =
      (17*(32+C)+D)*A*((n:ℝ)^(-(1/2):ℝ)*(n:ℝ)^(7/8:ℝ)) by ring,
    ← rpow_add hp,show -(1/2:ℝ)+7/8 = 3/8 by norm_num]
  linarith only [h₁,h₂,h₃]

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ w ∈ Ioc (0:ℝ) 1, 1000 ≤ (n:ℝ)*w → (n:ℝ)^(7/8:ℝ) ≤ (n:ℝ)*w →
        ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ t A : ℝ, Budget (entropy ν) α p t A →
          Estimate α t (fun s => ∫ x in labels, edge (entropy ν) n w s x)
            (C * (n:ℝ)^(-(1/2):ℝ) * A) := by
  obtain ⟨D,hD,hpair⟩ := Bound.pair hν
  obtain ⟨C,k,hC,hupper⟩ := Upper.bound hν ha ha'
  refine ⟨17*(32+C)+D,max 2 k,by positivity,?_⟩
  intro n hn w hw hnw hw' p hp t A h
  obtain ⟨hn₂,hnk⟩ := max_le_iff.mp hn
  obtain ⟨V,hm,hv,hu,hj⟩ := hupper n hnk
  have hh := log_pos (by linarith only [hnw] : 1 < (n:ℝ)*w*(1/16))
  have hh' := log_le_log (by linarith only [hnw] : 0 < (n:ℝ)*w*(1/16))
    (show (n:ℝ)*w*(1/16) ≤ (n:ℝ)*w*(1/12) by linarith only [hnw])
  have hl := hh.trans_le hh'
  have hq := lateral hν ha hp h hpair hn₂ hnw rfl rfl hl hh hm hv hu (hj p hp t A h)
  exact hq.relax (collect ha ha' hn₂ hw rfl hl hh hh' hw' hC hD h.one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Horizontal
end
