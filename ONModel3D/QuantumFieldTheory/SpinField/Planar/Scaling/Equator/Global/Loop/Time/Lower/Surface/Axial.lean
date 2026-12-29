module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
import UniqueCFT.Entropy.Contact.Motion

/-! Real-time commutation for windows separated along the real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (conjugate_mem)
open UniqueCFT.Geometry.Wedge
open Light (Index Patch)
open Light.Plane (Hilbert time time_unitary time_star observe rectangle localNet InRect
  operatorsOn operatorsOn_star localNet_le)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)

/-- Horizontally separated rectangular algebras commute after sufficiently small time translations. -/
def Axial : Prop :=
  ∀ a b c d : ℂ, b.re < c.re → ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℝ, |u| < δ →
      ∀ X ∈ localNet hν hV ht (rectangle a b), ∀ Y ∈ localNet hν hV ht (rectangle c d),
        Commute X (time hν hV ht (u : ℂ) * Y * time hν hV ht (-(u : ℂ)))

theorem axial_of_readings
    (h : ∀ a b c d : ℂ, b.re < c.re → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ, |u| < δ → ∀ (P Q : Patch) (X Y : Light.Ultra.operators Light.Wave.Layer),
        InRect V t (rectangle a b) P → InRect V t (rectangle c d) Q →
        Light.Wave.On V P X → Light.Wave.On V Q Y →
        Commute (time hν hV ht (u : ℂ) * observe hν hV ht Y * time hν hV ht (-(u : ℂ)))
          (observe hν hV ht X)) :
    Axial hν hV ht := by
  intro a b c d hab
  obtain ⟨δ, hδ, hread⟩ := h a b c d hab
  refine ⟨δ, hδ, fun u hu X hX Y hY => ?_⟩
  let e : Motion (Hilbert hν hV ht) :=
    Unitary.linearIsometryEquiv ⟨_, time_unitary hν hV ht u⟩
  have he (T : Hilbert hν hV ht →L[ℂ] Hilbert hν hV ht) :
      e.conjStarAlgEquiv T = time hν hV ht (u : ℂ) * T * time hν hV ht (-(u : ℂ)) := by
    change time hν hV ht (u : ℂ) * T * star (time hν hV ht (u : ℂ)) = _
    rw [← time_star hν hV ht (show 0 ≤ (u : ℂ).im by simp), Complex.conj_ofReal]
  have hcomm : conjugate e (localNet hν hV ht (rectangle c d)) ≤
      (localNet hν hV ht (rectangle a b)).commutant := by
    apply conjugate_le.mpr
    apply (localNet_le hν hV ht).mpr
    intro Q Z hQ hZ
    apply mem_conjugate.mpr
    change e.conjStarAlgEquiv (observe hν hV ht Z) ∈
      (Planar.algebra (fun D => operatorsOn hν hV ht (InRect V t D)) (rectangle a b)).commutant
    rw [he, Planar.algebra_commutant, Planar.mem_dual]
    intro T hT
    have hreadT : T ∈ operatorsOn hν hV ht (InRect V t (rectangle a b)) := by
      rcases hT with hT | hT
      · exact hT
      · exact star_star T ▸ operatorsOn_star hν hV ht hT
    obtain ⟨P, W, hP, hW, rfl⟩ := hreadT
    exact (hread u hu P Q W Z hP hQ hW hZ).symm.eq
  have hm := hcomm (conjugate_mem e hY)
  rw [he] at hm
  exact VonNeumannAlgebra.mem_commutant_iff.mp hm X hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
