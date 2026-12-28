module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Slide.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Estimate

/-! # A common analytic shear disk at every allowed imaginary height -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open QFTInfra.Foundation
open NonGaussian (betaChi)
open Grid (Law)
open Shear (gamma slide)
open Real (exp)

variable {N A R η b : ℝ} {ν : Law} {t j k : Fin 3} {n d : ℕ}

theorem slides_of_frame (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N) :
    Slides (signal P) R N 1000 where
  thin _ _ _ _ _ l _ _ _ hb hx ht := thin_signal P hν hn hr hb l hx ht.le
  disk d _ hd t j l x b η hb hx ht := by
    have hη : cutoff R ≤ η := by linarith only [ht,hx.pos]
    refine ⟨slideChart P hx.axis l x b η, (slideChart_holo _ _ _ _ _ _).differentiableOn,
      ?_, fun a _ => slideChart_real _ _ _ _ _ _ a⟩
    intro z hz
    exact slideChart_le P hν hn hr hA ha hd l hx hη hb
      (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

theorem slides (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ R : ℝ, exp (N^200) ≤ R →
      ∀ ν : Law, IsFreeBoundaryState betaChi ν → ∀ P : Frames ν R A,
        Slides (signal P) R N 1000 := by
  filter_upwards [Filter.eventually_ge_atTop (2000:ℝ), Filter.eventually_ge_atTop A] with N hn ha
  intro R hr ν hν P
  exact slides_of_frame P hν hn hr hA ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
