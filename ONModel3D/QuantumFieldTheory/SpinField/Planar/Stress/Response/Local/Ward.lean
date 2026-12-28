module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Ward

/-! The smoothed Ward identity from the cell expansion. The two local
remainders are controlled on their initial cubes. The truncation estimate
is retained as an exponential tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Mesh Displacement


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable} {K : Set (Point 2)} {u : Test}

variable {h : ℕ → ℝ} {a δ A ε₁ ε₂ D₁ D₂ : ℝ} {Q : Microscopic}

/-- The finite-table expansion before applying any mirror estimate.
The two site arrays are the homogeneous quadratic and Taylor remainder
insertions, with the root intensity already included. -/
def Expansion (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Q : Microscopic) (h : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ u : Test, ∃ (R : Region u) (Y Z : ℕ → Site → Observable),
    Initial R ν h A 1 Odd Y ∧ Initial R ν h A 2 (Centered ν) Z ∧
    ∃ c C q : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      |Smoothing.translation ν z (mesh n) u (h n) -
        (Smoothing.response ν z Q n u (h n) +
          R.total ν z n (h n) (Y n) + R.total ν z n (h n) (Z n))| ≤
        C * (h n ^ (-q) * Real.exp (-(c * depth A (h n))))

theorem Expansion.smoothed (he : Expansion ν z Q h A)
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν) (hp : SpinPrediction z)
    (hh : ReportScaleBound h a δ) (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hA : 1 < A) (htw : Current.BoundedTwist) (hdet : Shell.Detects ν)
    (ho : OddGain ν ε₁ D₁) (hv : EvenGain ν ε₂ D₂)
    (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (hd₁ : 0 < D₁) (hd₂ : 0 < D₂) :
    Smoothing.WardLimit ν z Q h := by
  intro u
  obtain ⟨R, Y, Z, hy, hz, c, C, q, hc, _, herr⟩ := he u
  have hY := hy.tendsto_total (odd_wall_gain hν htw hdet ho h₁ hd₁)
    (by positivity) (ε := ε₁) (by push_cast; ring) h₁ hν hw hp hh ht (zero_le_one.trans hA.le)
  have hZ := hz.tendsto_total (even_wall_gain hν htw hdet hv h₂ hd₂)
    (by positivity) (ε := ε₂) (by push_cast; ring) h₂ hν hw hp hh ht (zero_le_one.trans hA.le)
  have htail := (tendsto_tail hh hA hc q).const_mul C
  rw [mul_zero] at htail
  have htotal : Tendsto (fun n => Smoothing.translation ν z (mesh n) u (h n) -
      (Smoothing.response ν z Q n u (h n) +
        R.total ν z n (h n) (Y n) + R.total ν z n (h n) (Z n))) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using herr) htail
  have hf := ((htotal.add hY).add hZ).neg
  rw [zero_add, zero_add, neg_zero] at hf
  exact hf.congr fun n => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
