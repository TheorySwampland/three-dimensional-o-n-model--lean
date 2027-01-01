module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition

/-! The chart used by the curvature identity has a logarithmic
outer cutoff and an exponentially small probe. At this scale
the auxiliary chord gate can be removed on the entire support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Critical Motion
open scoped Topology

def raw (F : Frame) (w : Window) (M b_x b_h t s : ℝ) :=
  probe F w t s (exp (-M)) (b_x*M) (exp (-(b_h*M)))

def rawCoefficient (w : Window) (t s : ℝ) (x y : Point 2) :=
  cut w.L y * (1 - cut w.a y) * (2 * (b t s x ⬝ᵥ y))

def rawEntry (F : Frame) (w : Window) (t s h : ℝ) (x : Point 2) (u : ℝ) (z : Site) :=
  rawCoefficient w t s x (F.position z) * drive F w t s h x u z

def rawMoment (F : Frame) (w : Window) (t s h : ℝ) (x : Point 2) (u : ℝ) :=
  ∑ z ∈ box (F.extent w.L), ((exp F.t)^3)⁻¹ * rawEntry F w t s h x u z

def ungated (F : Frame) (w : Window) (t s n h : ℝ) :=
  ∫ u in (0 : ℝ)..1, ∫ x, outer t s n x u * rawMoment F w t s h x u

theorem raw_eq (F : Frame) (w : Window) (M b_x b_h t s : ℝ)
    (hc : ∀ u ∈ Icc (0:ℝ) 1, ∀ x, outer t s (b_x*M) x u ≠ 0 →
      ∀ y : Point 2, cut w.L y ≠ 0 → cut w.a y ≠ 1 →
        movingGate s (exp (-M)) (lengthLog t s x u) y = 1) :
    raw F w M b_x b_h t s = ungated F w t s (b_x*M) (exp (-(b_h*M))) := by
  unfold raw probe ungated
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : outer t s (b_x*M) x u = 0
  · simp only [hx,zero_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun z _ => ?_)
  unfold entry coefficient rawEntry rawCoefficient
  by_cases h₁ : cut w.L (F.position z) = 0
  · simp [h₁]
  by_cases h₂ : cut w.a (F.position z) = 1
  · simp [h₂]
  rw [hc _ hu x hx _ h₁ h₂,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
