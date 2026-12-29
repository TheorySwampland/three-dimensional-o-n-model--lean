module

public import UniqueCFT.Entropy.Inner.Crown.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Geometry

/-! Restrict the abscissa to a strip of width at most twice the arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Polygon
open Leakage (labels seam extent_bounds)

variable {S : Finset Sweep.Site → ℝ} {M w N r X x : ℝ} {n : ℕ}

def strip (n : ℕ) (w N : ℝ) := Icc (2*N*sin (angle n)) (2*w*N)

theorem strip_sub (hw : w ≤ 1) (hN : 0 < N) : strip n w N ⊆ crossSection n N :=
  Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hw]) hN.le)

theorem side_range (hn : 256 ≤ n) (hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w)
    (hr : 0 < r) (hx : x ∈ labels) :
    w*r/16 ≤ side n (UniqueCFT.Geometry.Polygon.radius n w x r) r ∧
      side n (UniqueCFT.Geometry.Polygon.radius n w x r) r ≤ w*r := by
  simpa only [Leakage.extent,exp_log hr] using
    extent_bounds (by omega) hw hnw (t := log r) hx

theorem abscissa_strip (hn : 256 ≤ n) (hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w)
    (hN : 0 < N) (hr : r ∈ Icc N (2*N)) (hx : x ∈ labels) :
    abscissa n w r x ∈ strip n w N := by
  have hp := hN.trans_le hr.1
  have hs := sine_bounds hn
  have hh := side_range hn hw hnw hp hx
  have he : sin (angle n) ≤ w/32 := hs.2.trans (by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    linarith only [hnw])
  have ht := mul_le_mul_of_nonneg_left he hp.le
  unfold abscissa
  have hm := mul_le_mul_of_nonneg_left hr.2 hw.le
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hr.1 hs.1,hh.1,ht]
  · linarith only [hh.2,ht,hm,mul_pos hw hN]

theorem speed_bound (hn : 256 ≤ n) (hw : 0 < w) (hN : 0 < N) (hr : r ∈ Icc N (2*N)) :
    w*N ≤ sideSpeed n w r / 2 := by
  have ht := mul_le_mul_of_nonneg_left hr.1 hw.le
  have he := mul_le_mul_of_nonneg_right (sideFactor_bounds (by omega : 2 ≤ n)).1
    (mul_pos hw (hN.trans_le hr.1)).le
  unfold sideSpeed
  linarith only [he,ht,mul_pos hw hN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
