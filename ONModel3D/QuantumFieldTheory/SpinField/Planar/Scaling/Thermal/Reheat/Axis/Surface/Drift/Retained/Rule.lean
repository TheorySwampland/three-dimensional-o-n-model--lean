module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Polygon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Rule

/-! Select one polygonal rule for every thermal row before choosing the strip and cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Equator.Loop.Probe.Straight.Leakage (edge seam labels)
open Index (opening)

variable {v w D C : ℝ} {n : ℕ}

private theorem arc (hn : 256 ≤ n) (ha' : α < 1/64) (hD : 0 ≤ D)
    (h : Budget S α p t A) :
    opening n * (D * (n:ℝ)^(4+2*α) * (1+smooth α (Tube.arm S 1) t)) ≤
      2*D*(n:ℝ)^(-(1/2):ℝ)*A := by
  have hs := (Index.cut hn).1.1
  have hs' : 1+smooth α (Tube.arm S 1) t ≤ 2*A := by linarith only [h.unit,h.one]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ D*(n:ℝ)^(4+2*α))) hs.le).trans ?_
  have hi := zero_le_one.trans h.one
  linarith only [mul_le_mul_of_nonneg_right (seam_rate ha' hn)
    (mul_nonneg hD hi)]

theorem polygon (hI : Input) (τ : Length.Band) (ha : 0 < α) (ha' : α < 1/64)
    (h : Budget (Surface.entropy τ) α p t A) (hv : v ∈ Ioc (0:ℝ) 1)
    (hw : w ∈ Ioc (0:ℝ) 1) (hwv : w ≤ v) (hn : 256 ≤ n)
    (hnw : 1000 ≤ (n:ℝ)*w) (hD : 0 ≤ D)
    (he : Estimate α t (fun s => ∫ x in labels, edge (Surface.entropy τ) n w s x)
      (C * (n:ℝ)^(-(1/2):ℝ) * A))
    (hc : Estimate α t (fun s => ∫ x in labels, seam (Surface.entropy τ) n w s x)
      (D * (n:ℝ)^(4+2*α) * (1+smooth α (Tube.arm (Surface.entropy τ) 1) t))) :
    smooth α (Equator.Loop.Probe.Straight.loss (Surface.entropy τ) (opening n/2) v) t ≤
      w/v * (w^(-1/4:ℝ)*A) + 96*(C+2*D)*(n:ℝ)^(-(1/2):ℝ)*A := by
  have hs := Surface.strip τ
  have hi := Drift.Prefix.straight hI τ ha t
  obtain ⟨hb,hd⟩ := Index.cut hn
  have hu := Compare.hard hs ha hv.1 hd.1 hi
  have hl := Compare.hard hs ha hw.1 hd.1 hi
  have hw' : Estimate α t (Equator.Loop.Probe.Straight.loss (Surface.entropy τ) (opening n/2) w) (w^(-1/4:ℝ)*A) :=
    ⟨hl.1,hl.2.trans (h.arm w hw)⟩
  have hj := (hc.mul hb.1.le).relax (arc hn ha' hD h)
  have hz := (hw'.mul (div_nonneg hw.1.le hv.1.le)).add
    ((he.add hj).mul (by norm_num : (0:ℝ) ≤ 96))
  refine (Equator.Loop.Time.Solo.smooth_mono ha hu.1 hz.1 ?_).trans (hz.2.trans_eq (by ring))
  exact Leakage.label_split hs (Surface.entropy_reflection τ) (by omega) hw hnw hwv hb.1 hb.2

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α : ℝ}

open Index (opening sides)

theorem rule (hI : Input) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ Q, ∀ τ : Length.Band, Rule (Surface.entropy τ) α Q := by
  obtain ⟨D,hD,hc⟩ := Drift.Retained.Crown.bound hI ha ha'
  obtain ⟨C,n₀,hC,he⟩ := Drift.Retained.Horizontal.bound hI ha ha'
  have hh := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).const_mul
    (96*(C+2*D))
  rw [mul_zero] at hh
  obtain ⟨Q,hQ,hQ',hq⟩ := ((eventually_ge_atTop (1000:ℝ)).and
    ((eventually_ge_atTop (n₀:ℝ)).and
      (hh.eventually_le_const (by norm_num : (0:ℝ)<1/4)))).exists
  refine ⟨Q,fun τ => ⟨hQ,fun w hw v hv hwv p hp t A h => ?_⟩⟩
  obtain ⟨hn,_,hnw,hw'⟩ := Index.large hQ hw
  have hn' : n₀ ≤ sides Q w := by exact_mod_cast hQ'.trans hn
  have ho : 256 ≤ sides Q w := by
    have : (256:ℝ) ≤ (sides Q w:ℝ) := by linarith only [hn,hQ]
    exact_mod_cast this
  refine (polygon hI τ ha ha' h hv hw hwv ho hw' hD (he τ _ hn' w hw hw' hnw p hp t A h)
    (hc τ _ ho w hw hw' t)).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans h.one)
  refine (mul_le_mul_of_nonneg_left (Index.small hQ hw)
    (show 0 ≤ 96*(C+2*D) by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained
end
