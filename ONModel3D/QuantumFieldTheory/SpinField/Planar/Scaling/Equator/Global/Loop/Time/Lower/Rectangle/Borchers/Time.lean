module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Center
public import UniqueCFT.Conformal.Domain.Tube
public import UniqueCFT.Geometry.Wedge.Flow
import UniqueCFT.Analysis.Modular.Gaussian.Morera

/-! The physical time flow, its analytic axis, and the time-fixed vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Set Metric Filter MeasureTheory
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Geometry.Wedge (Translation Flow Motion)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Modular.Table (translation)
open Light (Index)
open Light.Plane (Hilbert localNet origin)
open NonGaussian (betaChi)
open scoped Topology

def timeFlow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Translation H) :
    Flow (Motion H) where
  atTime s := translation T (slice s 0)
  add s r := by rw [← translation_add,slice_add,zero_add]

private theorem strong_upper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : ℂ → H}
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hh : ∀ x : H, DifferentiableOn ℂ (fun z => inner ℂ x (f z)) {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := by
  let r (z : ℂ) : ℂ := (z.re : ℂ) + (max 0 z.im : ℝ) * Complex.I
  have hrcont : Continuous r :=
    (Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp (continuous_const.max Complex.continuous_im)).mul continuous_const)
  have hr (z : ℂ) : 0 ≤ (r z).im := by
    simp [r,Complex.add_im,Complex.mul_im]
  let F := f ∘ r
  have hF : Continuous F := hc.comp_continuous hrcont hr
  have he (z : ℂ) (hz : 0 < z.im) : F z = f z := by
    change f (r z) = f z
    simp only [r,max_eq_right hz.le,Complex.re_add_im]
  have hFD : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn
      (isOpen_lt continuous_const Complex.continuous_im)).mp
    refine ⟨?_,hF.continuousOn⟩
    intro z w hsub
    apply ext_inner_left ℂ
    intro x
    change innerSL ℂ x (Complex.wedgeIntegral z w F) =
      innerSL ℂ x (-Complex.wedgeIntegral w z F)
    rw [map_neg,UniqueCFT.Modular.map_wedgeIntegral _ hF,
      UniqueCFT.Modular.map_wedgeIntegral _ hF]
    have htest : DifferentiableOn ℂ (innerSL ℂ x ∘ F) {z : ℂ | 0 < z.im} :=
      (hh x).congr (fun v hv => congrArg (innerSL ℂ x) (he v hv))
    exact htest.isConservativeOn z w hsub
  exact hFD.congr (fun z hz => (he z hz).symm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}

def clockAxis (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) : TubeAxis (Hilbert hν hV ht) where
  act := Light.Plane.time hν hV ht
  upper x := by
    refine ⟨strong_upper (Light.Plane.time_continuous hν hV ht x)
        (fun y => Light.Plane.time_holomorphic hν hV ht y x),
      Light.Plane.time_continuous hν hV ht x,?_⟩
    intro z hz
    exact ((Light.Plane.time hν hV ht z).le_of_opNorm_le
      (Light.Plane.time_norm hν hV ht hz) x).trans_eq (one_mul _)

theorem time_unique {hν : IsFreeBoundaryState betaChi ν}
    {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}
    (hgen : Generation hν hV ht) (hl : ExteriorTest hν hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet hν hV ht D) (origin hν hV ht))
    {T : Translation (Hilbert hν hV ht)} (hT : Spatial T (localNet hν hV ht))
    (hv : ∀ p, T.op p (origin hν hV ht) = origin hν hV ht)
    (hz : ∀ x : Hilbert hν hV ht, (∀ s : ℝ, T.op (slice s 0) x = x) →
      ∀ y : ℂ, T.op (UniqueCFT.Geometry.Pulse.plane y) x = x)
    (x : Hilbert hν hV ht) (hx : ∀ s : ℝ, T.op (slice s 0) x = x) :
    x = inner ℂ (origin hν hV ht) x • origin hν hV ht :=
  fixed_unique hgen.generated hT (fun hd hdis => hl.apart hd hdis)
    (irreducible hgen hl hcy) (hcy _ isOpen_ball (nonempty_ball.mpr one_pos))
    (Light.Plane.origin_norm hν hV ht) hv (hz x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
