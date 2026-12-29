module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Local
import Mathlib.Tactic.Linarith

/-! Translating a framed observation sufficiently far to the right
places it in a fixed-size rectangle beyond any prescribed vertical line. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le Framed InRect samplePoint rectangle mem_rectangle observe localNet localNet_mono)

private theorem framed_rectangle {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    {P : Light.Patch} {K : ℝ}
    (hP : ∀ᶠ p : Light.Index in V, ∀ x ∈ P p.1 p.2.1, ∀ j : Fin 2,
      |(x j : ℝ)| ≤ K * Real.exp (t p.1)) :
    ∀ᶠ p : Light.Index in V, ∀ x ∈ P p.1 p.2.1,
      samplePoint t p.1 x ∈ rectangle ⟨-K,-K⟩ ⟨K,K⟩ := by
  filter_upwards [hP] with p hp x hx
  have hb (j : Fin 2) : |Real.exp (-(t p.1)) * (x j : ℝ)| ≤ K := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm] using hp x hx j
  have hr : (samplePoint t p.1 x).re = Real.exp (-(t p.1)) * (x 0 : ℝ) := by
    rw [samplePoint,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Sweep.embed_re]
  have hi : (samplePoint t p.1 x).im = Real.exp (-(t p.1)) * (x 1 : ℝ) := by
    rw [samplePoint,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Sweep.embed_im]
  have h₀ := abs_le.mp (hb 0)
  have h₁ := abs_le.mp (hb 1)
  rw [mem_rectangle,hr,hi]
  exact ⟨⟨h₀.1,h₁.1⟩,⟨h₀.2,h₁.2⟩⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

theorem away {P : Light.Patch} {X : Light.Ultra.operators Light.Wave.Layer}
    (hP : Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∃ c d : ℂ, C < c.re ∧
      shift hν hW ht (u:ℂ) * observe hν (nested_le U hW) ht X * shift hν hW ht (-(u:ℂ)) ∈
        localNet hν (nested_le U hW) ht (rectangle c d) := by
  obtain ⟨K,_,hK⟩ := hP
  filter_upwards [eventually_ge_atTop (C+K+2)] with u hu
  let c : ℂ := ⟨u-K-1,-K-1⟩
  let d : ℂ := ⟨u+K+1,K+1⟩
  let D : Set ℂ := {z | c.re < z.re ∧ c.im < z.im ∧ z.re < d.re ∧ z.im < d.im}
  have hD : IsOpen D :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hsub : D ⊆ rectangle c d := by
    intro z hz
    exact mem_rectangle.mpr ⟨⟨hz.1.le,hz.2.1.le⟩,⟨hz.2.2.1.le,hz.2.2.2.le⟩⟩
  have hpatch : InRect (nested U W) t ((·+(u:ℂ)) ⁻¹' D) P := by
    refine ⟨⟨-K,-K⟩,⟨K,K⟩,?_,framed_rectangle hK⟩
    intro z hz
    obtain ⟨⟨hr,hi⟩,⟨hr',hi'⟩⟩ := mem_rectangle.mp hz
    change u-K-1 < (z+(u:ℂ)).re ∧ -K-1 < (z+(u:ℂ)).im ∧
      (z+(u:ℂ)).re < u+K+1 ∧ (z+(u:ℂ)).im < K+1
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    exact ⟨by linarith only [hr],by linarith only [hi],by linarith only [hr'],by linarith only [hi']⟩
  refine ⟨c,d,?_,(localNet_mono hν (nested_le U hW) ht hsub) ?_⟩
  · change C < u-K-1
    linarith only [hu]
  exact observation hν hW ht (u:ℂ) D hD P X hpatch hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
