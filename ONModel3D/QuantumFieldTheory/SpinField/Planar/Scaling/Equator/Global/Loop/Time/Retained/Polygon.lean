module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Lateral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare.Hard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average the two arc prices at the chosen angular cut. The
horizontal price is already normalized by the side length. The
extra angular width at the common arc pays for its larger cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Probe.Straight.Leakage (edge seam labels)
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

theorem polygon (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64)
    (h : Budget (entropy ν) α p t A) (hv : v ∈ Ioc (0:ℝ) 1)
    (hw : w ∈ Ioc (0:ℝ) 1) (hwv : w ≤ v) (hn : 256 ≤ n)
    (hnw : 1000 ≤ (n:ℝ)*w) (hD : 0 ≤ D)
    (he : Estimate α t (fun s => ∫ x in labels, edge (entropy ν) n w s x)
      (C * (n:ℝ)^(-(1/2):ℝ) * A))
    (hc : Estimate α t (fun s => ∫ x in labels, seam (entropy ν) n w s x)
      (D * (n:ℝ)^(4+2*α) * (1+smooth α (Tube.arm (entropy ν) 1) t))) :
    smooth α (loss (entropy ν) (opening n/2) v) t ≤
      w/v * (w^(-1/4:ℝ)*A) + 96*(C+2*D)*(n:ℝ)^(-(1/2):ℝ)*A := by
  have hs := Plane.strip hν
  have hi := Prefix.straight hν ha t
  obtain ⟨hb,hd⟩ := Index.cut hn
  have hu := Compare.hard hs ha hv.1 hd.1 hi
  have hl := Compare.hard hs ha hw.1 hd.1 hi
  have hw' : Estimate α t (loss (entropy ν) (opening n/2) w) (w^(-1/4:ℝ)*A) :=
    ⟨hl.1,hl.2.trans (h.arm w hw)⟩
  have hj := (hc.mul hb.1.le).relax (arc hn ha' hD h)
  have hz := (hw'.mul (div_nonneg hw.1.le hv.1.le)).add
    ((he.add hj).mul (by norm_num : (0:ℝ) ≤ 96))
  refine (Solo.smooth_mono ha hu.1 hz.1 ?_).trans (hz.2.trans_eq (by ring))
  exact Leakage.label_split hs (Plane.reflection hν) (by omega) hw hnw hwv hb.1 hb.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
