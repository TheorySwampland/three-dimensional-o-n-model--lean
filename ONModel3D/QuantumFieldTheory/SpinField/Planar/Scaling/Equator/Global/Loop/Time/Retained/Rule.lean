module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Polygon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Horizontal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a single prefactor for all arm lengths, centers and
admissible angular powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Index (opening sides)
variable {Q w v : ℝ}

def angle (Q w : ℝ) := opening (sides Q w) / 2
def coefficient (Q : ℝ) := 2*(2*Q)^6

theorem coefficient_nonneg (Q : ℝ) : 0 ≤ coefficient Q := by
  unfold coefficient
  positivity

structure Rule (S : Finset Sweep.Site → ℝ) (α Q : ℝ) : Prop where
  large : 1000 ≤ Q
  split : ∀ w ∈ Ioc (0:ℝ) 1, ∀ v ∈ Ioc (0:ℝ) 1, w ≤ v →
    ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ t A : ℝ, Budget S α p t A →
      smooth α (loss S (angle Q w) v) t ≤
        w/v * (w^(-1/4:ℝ)*A) + (1/4:ℝ)*w^4*A

theorem Rule.size (h : Rule S α Q) (hw : w ∈ Ioc (0:ℝ) 1) :
    angle Q w ∈ Ioc (0:ℝ) 1 := by
  have hn := (Index.large h.large hw).1
  have hi : (256:ℝ) ≤ (sides Q w:ℝ) := by linarith only [h.large,hn]
  exact (Index.cut (show 256 ≤ sides Q w by exact_mod_cast hi)).2

theorem rule (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ Q, Rule (entropy ν) α Q := by
  obtain ⟨D,hD,hc⟩ := Crown.bound hν ha ha'
  obtain ⟨C,n₀,hC,he⟩ := Horizontal.bound hν ha ha'
  have hh := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).const_mul
    (96*(C+2*D))
  rw [mul_zero] at hh
  obtain ⟨Q,hQ,hQ',hq⟩ := ((eventually_ge_atTop (1000:ℝ)).and
    ((eventually_ge_atTop (n₀:ℝ)).and
      (hh.eventually_le_const (by norm_num : (0:ℝ)<1/4)))).exists
  refine ⟨Q,hQ,fun w hw v hv hwv p hp t A h => ?_⟩
  obtain ⟨hn,_,hnw,hw'⟩ := Index.large hQ hw
  have hn' : n₀ ≤ sides Q w := by exact_mod_cast hQ'.trans hn
  have ho : 256 ≤ sides Q w := by
    have : (256:ℝ) ≤ (sides Q w:ℝ) := by linarith only [hn,hQ]
    exact_mod_cast this
  refine (polygon hν ha ha' h hv hw hwv ho hw' hD (he _ hn' w hw hw' hnw p hp t A h)
    (hc _ ho w hw hw' t)).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans h.one)
  refine (mul_le_mul_of_nonneg_left (Index.small hQ hw)
    (show 0 ≤ 96*(C+2*D) by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
end
