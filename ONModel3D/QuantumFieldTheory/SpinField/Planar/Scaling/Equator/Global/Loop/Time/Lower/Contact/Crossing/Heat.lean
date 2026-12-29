module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat

/-! Identify the ordered physical coefficients with the ordered ambient heat products on the whole strip. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Complex Filter MeasureTheory StatisticalMechanics
open Light (Index Patch)
open Light.Plane (Hilbert time clock Framed observe realize time_add realize_time observe_heat)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
  {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
  (ht : Tendsto t U atTop)

theorem observe_complex_heat {w : ℂ} (hw : 0 < w.im) {P : Patch}
    {X : operators Light.Wave.Layer} (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (x : Hilbert hν hV ht) :
    (clock hν t).evolution V w (operator V X (realize hν hV ht x)) =
      realize hν hV ht (time hν hV ht w (observe hν hV ht X x)) := by
  let r : ℂ := w.re
  let g : ℂ := (w.im : ℂ)*I
  have hr : 0 ≤ r.im := by simp [r]
  have hg : 0 ≤ g.im := by simpa [g] using hw.le
  have he : r + g = w := re_add_im w
  have hheat := observe_heat hν hV ht hw X x hP hX
  rw [← he,(clock hν t).evolution_add V hr hg,time_add hν hV ht hr hg,
    mul_apply_eq_comp,mul_apply_eq_comp,hheat,realize_time hν hV ht hr]

theorem plus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P Q : Patch} {X Y : operators Light.Wave.Layer}
    (hP : Framed V t P) (hQ : Framed V t Q) (hX : Light.Wave.On V P X) (hY : Light.Wave.On V Q Y)
    (x y : Hilbert hν hV ht) :
    plus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y z =
      inner ℂ (realize hν hV ht x)
        ((clock hν t).evolution V (((s : ℂ)-z)*I)
          (operator V X ((clock hν t).evolution V (z*I)
            (operator V Y ((clock hν t).evolution V ((s : ℂ)*I) (realize hν hV ht y)))))) := by
  have hs₀ : 0 ≤ ((s : ℂ)*I).im := by simpa using (hz.trans hs).le
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 < (((s : ℂ)-z)*I).im := by simpa using sub_pos.mpr hs
  unfold plus
  rw [← (realize hν hV ht).inner_map_map x,
    ← observe_complex_heat hν hV ht hz₂ hP hX,
    ← observe_complex_heat hν hV ht hz₁ hQ hY,
    ← realize_time hν hV ht hs₀]

theorem minus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P Q : Patch} {X Y : operators Light.Wave.Layer}
    (hP : Framed V t P) (hQ : Framed V t Q) (hX : Light.Wave.On V P X) (hY : Light.Wave.On V Q Y)
    (x y : Hilbert hν hV ht) :
    minus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y (-z) =
      inner ℂ (realize hν hV ht x)
        ((clock hν t).evolution V ((s : ℂ)*I)
          (operator V Y ((clock hν t).evolution V (z*I)
            (operator V X ((clock hν t).evolution V (((s : ℂ)-z)*I) (realize hν hV ht y)))))) := by
  have hs₀ : 0 < ((s : ℂ)*I).im := by simpa using hz.trans hs
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 ≤ (((s : ℂ)-z)*I).im := by simpa using sub_nonneg.mpr hs.le
  unfold minus
  rw [neg_neg,← sub_eq_add_neg,← (realize hν hV ht).inner_map_map x,
    ← observe_complex_heat hν hV ht hs₀ hQ hY,
    ← observe_complex_heat hν hV ht hz₁ hP hX,
    ← realize_time hν hV ht hz₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
