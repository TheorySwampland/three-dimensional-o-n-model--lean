module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMoment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.HarmonicReading
import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Alignment
import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Fourth
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Positive harmonic moments for continuity/small.md, lines 43–44.
In dimension two the chosen coordinate pair carries the whole spin.
A permutation aligns the maximizing axis with the planar plus state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Longitudinal
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {β : ℝ}

private theorem harmonic_planar {x y : Fin (2 : ℕ+)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : Face.IsMaximal β x ν) (hβ : 0 < β) (hxy : x ≠ y) (l : ℕ) :
    spontaneousMagnetization 2 β ^ (l^2) ≤
      axisMean ν (fun s => Length.harmonic x y l s.val) := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap x 0)
  have hx (v : SpinSpace 2) : U v 0 = v x := by
    change v (Equiv.swap x 0 0) = _
    rw [Equiv.swap_apply_right]
  have hy (v : SpinSpace 2) : U v 1 = v y := by
    change v (Equiv.swap x 0 1) = _
    have hne := (Equiv.swap x 0).injective.ne (show (1 : Fin (2 : ℕ+)) ≠ 0 by decide)
    rw [Equiv.swap_apply_right] at hne
    have hn : (2 : ℕ+).val = 2 := rfl
    have he : Equiv.swap x 0 1 = y := by omega
    rw [he]
  have hc (v : SpinSpace 2) : XY.complexCoord v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := rfl
  have hμ : rotateLaw U ν = XY.plusState β := by
    apply (maximal_phase hβ (XY.plus_stationary hβ.le) (XY.plus_gibbs β)
      (XY.plus_length hβ.le)).2 _ (stationary_rotate U hν.stationary) (gibbs_rotate U hν.gibbs)
    rw [magnetization_rotate, XY.plus_mean hβ.le]
    apply XY.complexCoord.injective
    have he : XY.complexCoord XY.axis.val = 1 := congrArg Subtype.val XY.point_axis
    have hz : magnetization ν y = 0 := (axisMean_axisValue ν y).symm.trans (axisMean_other hν hxy)
    rw [XY.complexCoord.map_smul, he, hc, hx, hy, hν.coordinate, hz]
    simp
  have hp := XY.plus_site_power hβ.le 0 l
  rw [← hμ, XY.moment, rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable
      (XY.continuous_character _).aestronglyMeasurable] at hp
  refine hp.trans_eq ?_
  have ht := (XY.continuous_character (XY.siteCharge 0 ^ l)).comp (rotateConfig U).continuous
  have hi := ht.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have hr : (∫ σ, (XY.character (XY.siteCharge 0 ^ l) (rotateConfig U σ)).re ∂ν.toMeasure) =
      (∫ σ, XY.character (XY.siteCharge 0 ^ l) (rotateConfig U σ) ∂ν.toMeasure).re :=
    integral_re hi
  rw [← hr, axisMean]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change (XY.character (XY.siteCharge 0 ^ l) (rotateConfig U σ)).re =
    Length.harmonic x y l (σ 0).val
  rw [XY.character, ContinuousMonoidHom.pow_apply, Circle.coe_pow]
  change ((XY.complexCoord (U (σ 0).val)) ^ l).re = _
  rw [hc, hx, hy, mul_comm]
  rfl

variable {N : ℕ+} {x y : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem harmonic_lower (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) {l : ℕ} (hl : 0 < l) :
    spontaneousMagnetization N β ^ (l^2) ≤
      axisMean ν (fun s => Length.harmonic x y l s.val) := by
  by_cases hN : 3 ≤ N.val
  · have he := ergodic_of_pure hν.stationary (hν.pure hN hβ)
    have hx : 0 < magnetization ν x := hν.coordinate.symm ▸ hm
    have hy : magnetization ν y = 0 := (axisMean_axisValue ν y).symm.trans (axisMean_other hν hxy)
    have h := Hidden.harmonic_lower hxy hN hβ he hx hy hl
    rw [hν.coordinate] at h
    exact h
  have hn : N = 2 := PNat.eq (by change N.val = 2; omega)
  subst N
  exact harmonic_planar hν hβ hxy l

theorem harmonic_two_pos (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    0 < axisMean ν (axisValue x ^ 2 - axisValue y ^ 2) := by
  have h := harmonic_lower hν hβ hm hxy (l := 2) (by decide)
  simp only [Length.harmonic_two] at h
  exact (pow_pos hm _).trans_le h

theorem harmonic_four (x y : Fin N) (s : SpinSpace N) :
    Length.harmonic x y 4 s = (s x)^4 - 6 * ((s x)^2 * (s y)^2) + (s y)^4 := by
  have h (z : ℂ) : z^4 = z^2 * z^2 := pow_add z 2 2
  rw [Length.harmonic, h]
  simp [sq]
  ring

theorem harmonic_four_pos (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    0 < axisMean ν (axisValue x ^ 4 - (6 : ℝ) • (axisValue x ^ 2 * axisValue y ^ 2) +
      axisValue y ^ 4) := by
  have h := harmonic_lower hν hβ hm hxy (l := 4) (by decide)
  simp only [harmonic_four] at h
  exact (pow_pos hm _).trans_le h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
