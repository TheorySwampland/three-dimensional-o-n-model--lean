module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
import UniqueCFT.Entropy.Contact.Motion

/-! Local speed tests on microscopic readings imply finite propagation for the plane net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Filter Metric MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Table (translation)
open Light (Index Patch)
open Light.Plane (Hilbert time observe localNet InRect operatorsOn operatorsOn_star localNet_le)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)

/-- Small disks around spacelike points have commuting readings at the corresponding time difference. -/
def TimeTest : Prop :=
  ∀ (u : ℝ) (a b : ℂ), |u| < dist a b → ∃ d : ℝ, 0 < d ∧
    ∀ (P Q : Patch) (X Y : Light.Ultra.operators Light.Wave.Layer),
      InRect V t (ball a d) P → InRect V t (ball b d) Q →
      Light.Wave.On V P X → Light.Wave.On V Q Y →
      Commute (time hν hV ht u * observe hν hV ht X * time hν hV ht (-(u : ℂ)))
        (observe hν hV ht Y)

private theorem slice_neg_zero (u : ℝ) : -(slice u 0) = slice (-u) 0 := by
  have hh := slice_add (-u) u 0 0
  rw [neg_add_cancel, zero_add, slice_zero,
    show UniqueCFT.Geometry.Pulse.plane 0 = 0 from rfl] at hh
  exact (eq_neg_of_add_eq_zero_left hh).symm

theorem TimeTest.speed {hν : IsFreeBoundaryState betaChi ν}
    {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}
    (htest : TimeTest hν hV ht) {T : Translation (Hilbert hν hV ht)}
    (hc : ∀ s : ℝ, T.op (slice s 0) = time hν hV ht s) :
    Speed T (localNet hν hV ht) := by
  intro s r a b hab
  obtain ⟨d, hd, hlocal⟩ := htest (s - r) a b hab
  let e := translation T (slice (s - r) 0)
  have h₀ : Apart (conjugate e (localNet hν hV ht (ball a d)))
      (localNet hν hV ht (ball b d)) := by
    change conjugate e (localNet hν hV ht (ball a d)) ≤
      (localNet hν hV ht (ball b d)).commutant
    apply conjugate_le.mpr
    apply (localNet_le hν hV ht).mpr
    intro P X hP hX
    apply mem_conjugate.mpr
    change e.conjStarAlgEquiv (observe hν hV ht X) ∈
      (localNet hν hV ht (ball b d)).commutant
    have he : e.conjStarAlgEquiv (observe hν hV ht X) =
        time hν hV ht (s - r : ℝ) * observe hν hV ht X *
          time hν hV ht (-((s - r : ℝ) : ℂ)) := by
      change T.op (slice (s - r) 0) * observe hν hV ht X * T.op (-(slice (s - r) 0)) = _
      rw [slice_neg_zero, hc (s - r), hc (-(s - r)), Complex.ofReal_neg]
    rw [he]
    change _ ∈ (Planar.algebra
      (fun D => operatorsOn hν hV ht (InRect V t D)) (ball b d)).commutant
    rw [Planar.algebra_commutant, Planar.mem_dual]
    intro Y hY
    have hm : Y ∈ operatorsOn hν hV ht (InRect V t (ball b d)) := by
      rcases hY with hY | hY
      · exact hY
      · exact star_star Y ▸ operatorsOn_star hν hV ht hY
    obtain ⟨Q, Z, hQ, hZ, rfl⟩ := hm
    exact (hlocal P Q X Z hP hQ hX hZ).symm.eq
  have hshift : translation T (slice r 0) * e = translation T (slice s 0) := by
    ext x
    change (T.op (slice r 0) * T.op (slice (s - r) 0)) x = T.op (slice s 0) x
    rw [← T.add, slice_add, zero_add, add_comm r, sub_add_cancel]
  refine ⟨ball a d, ball b d, isOpen_ball, mem_ball_self hd, isOpen_ball, mem_ball_self hd, ?_⟩
  have hh := h₀.conjugate (translation T (slice r 0))
  rw [← conjugate_mul, hshift] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
