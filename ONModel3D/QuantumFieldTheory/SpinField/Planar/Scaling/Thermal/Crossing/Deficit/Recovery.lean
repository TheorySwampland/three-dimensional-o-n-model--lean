module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! A radial recovery tested on the laws with visible unit pairs
extends to all critical realizations. Under a twist bound the same
holds if recovery was tested only on non-Gaussian limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter NonGaussian
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {μ : Spectrum}

theorem Radial.axis_step (d : Radial Q Δ μ) :
    Equator.Rigid.line Q 1 < 4 * Equator.Rigid.line Q 2 := by
  have h : (1:ℝ) / 4 < 2 ^ (-2*Δ) := by
    rw [show (1:ℝ)/4 = 2 ^ (-(2:ℝ)) by rw [Real.rpow_neg zero_le_two,Real.rpow_two]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [d.upper])
  rw [d.line one_pos,d.line two_pos,Real.one_rpow,← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos d.unit.property)).mpr (by linarith only [h])

theorem recover_visible (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hr : ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
      HasFieldLimit atTop
        (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
      0 < Equator.Rigid.line Q 1 →
      ∃ (v : ℕ → ℕ) (L : Line Q) (Δ : ℝ) (μ : Spectrum), StrictMono v ∧
        Nonempty (Radial Q Δ μ) ∧ L.Dominates μ ∧ L.Visible μ ∧
        Estimate ν hS f (u := u ∘ v) (fun i => hup (v i)) L) :
    Recovers ν hS f := by
  have hs (Q : FieldLaw 2) (hQ : Q ∈ clusterLaws ν S f) (hp : 0 < Equator.Rigid.line Q 1) :
      Equator.Rigid.line Q 1 < 4 * Equator.Rigid.line Q 2 := by
    obtain ⟨w,hw,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
    obtain ⟨k,hk,hu⟩ := strictMono_subseq_of_tendsto_atTop ht
    have ha := vanishing_reciprocal hu (fun i => hw (k i))
    have hc := Selection.probe_limit_of_tendsto hν hS hf ha (hl.comp hk.tendsto_atTop)
    obtain ⟨_,_,_,_,_,⟨d⟩,_⟩ := hr _ _ _ hu hc hp
    exact d.axis_step
  intro u hup Q hu hl
  exact hr u hup Q hu hl (Crossing.all_positive_of_visible hν hS hf hs
    ⟨_,vanishing_reciprocal hu hup,hl.1⟩)

theorem recover_of_marginal (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (ht : Current.BoundedTwist)
    (hr : ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
      HasFieldLimit atTop
        (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
      HasNonGaussianMarginal Q →
      ∃ (v : ℕ → ℕ) (L : Line Q) (Δ : ℝ) (μ : Spectrum), StrictMono v ∧
        Nonempty (Radial Q Δ μ) ∧ L.Dominates μ ∧ L.Visible μ ∧
        Estimate ν hS f (u := u ∘ v) (fun i => hup (v i)) L) :
    Recovers ν hS f := by
  refine recover_visible hν hf fun u hup Q hu hl hp => hr _ _ Q hu hl ?_
  exact (Crossing.strict_of_axis hν hS hf ht ⟨_,vanishing_reciprocal hu hup,hl.1⟩ hp).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
