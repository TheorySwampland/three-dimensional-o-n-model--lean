module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Series
import Mathlib.Tactic.Linarith

/-! Changing variables makes the integral of a homogeneous principal independent of both the radius of the initial sphere and the shell number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Filter MeasureTheory
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Vector} {a b c d B R : ℝ}


theorem band_positive {z : Vector} (ha : 0 < a) (hz : z ∈ band 0 a b) : z ≠ 0 := by
  have h := ha.trans_le hz.1
  intro he
  simp [he,radius] at h

theorem band_constant (hB : 1 < B) (hR : 0 < R)
    {g : Vector → ℝ} (hg : ∀ r : ℝ, 0 < r → ∀ z ≠ 0, r^3 • g (r • z) = g z) (j : ℕ) :
    (∫ z in band 0 (shrinking R B (j+1)) (shrinking R B j), g z) =
      ∫ z in band 0 B⁻¹ 1, g z := by
  let a := shrinking R B j
  have ht : shrinking R B (j+1) = a * B⁻¹ := by
    simp only [a,shrinking,pow_succ,mul_inv,mul_assoc]
  have hd := shrinking_pos hR hB j
  refine Eq.trans ?_ ((band_change hd 0 B⁻¹ 1 g).trans ?_)
  · rw [mul_one,ht]
  refine setIntegral_congr_fun (band_measurable ..) (fun z hz => ?_)
  rw [zero_add]
  exact hg _ hd z (band_positive (inv_pos.mpr (one_pos.trans hB)) hz)

theorem contact_summable (hB : 1 < B) (hR : 0 < R)
    {f g : Vector → ℝ} (hf : ∀ z ≠ 0, radius z ≤ R → ContinuousAt f (x+z))
    (hg : ContinuousOn g {z | z ≠ 0})
    (hs : ∀ r : ℝ, 0 < r → ∀ z ≠ 0, r^3 • g (r • z) = g z)
    (h : ∃ δ > 0, IntegrableOn (fun z => f (x+z) - g z) (puncture δ)) :
    Summable fun j =>
      (∫ z in band x (shrinking R B (j+1)) (shrinking R B j), f z) -
        ∫ z in band 0 B⁻¹ 1, g z := by
  have ha := shrinking_anti hR hB
  have ht := shrinking_pos hR hB
  refine (shells_summable ha ht (shrinking_limit R hB) h).congr fun j => ?_
  have h₁ : shrinking R B j ≤ R := by simpa only [shrinking,pow_zero,inv_one,mul_one] using ha (Nat.zero_le j)
  have h₂ (z : Vector) (hz : shrinking R B (j+1) ≤ radius (z-0)) : z ≠ 0 := by
    intro he
    have h₀ := (ht (j+1)).trans_le hz
    simp [he,radius] at h₀
  have hi : IntegrableOn (fun z => f (x+z)) (band 0 (shrinking R B (j+1)) (shrinking R B j)) :=
    band_integrable fun z hz ht => (hf z (h₂ z hz)
      (by rw [sub_zero] at ht; exact ht.trans h₁)).comp
        (continuousAt_const.add continuousAt_id)
  have hj : IntegrableOn g (band 0 (shrinking R B (j+1)) (shrinking R B j)) :=
    band_integrable fun z hz _ => hg.continuousAt (isOpen_ne.mem_nhds (h₂ z hz))
  rw [integral_sub hi hj,band_constant hB hR hs,band_shift x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
