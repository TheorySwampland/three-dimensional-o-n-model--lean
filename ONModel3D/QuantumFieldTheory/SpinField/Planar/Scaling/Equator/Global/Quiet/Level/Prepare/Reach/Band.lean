module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier
import Mathlib.Tactic.Linarith

/-! A rotated half-plane trace can be read from the open sector up to
either boundary. A small normal translation into the sector is possible
because the compact support leaves a gap at the edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real NonGaussian Set
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Recovery.Strong.Magnetic (info)
open scoped Matrix Topology

variable {a b δ d : ℝ}

/-- Choose a sign of translation allowed at a boundary angle. -/
private theorem inside_eventually (hδ : 0 < δ) (ha : a ∈ Icc 0 π)
    (h₀ : a = 0 → d = 1) (h₁ : a = π → d = -1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < cos a * (d*s) + sin a * δ := by
  rcases ha.1.eq_or_lt with he | h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [h₀ he.symm,← he,cos_zero,sin_zero,one_mul,one_mul,zero_mul,add_zero]
    exact hs
  rcases ha.2.eq_or_lt with he | h'
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [h₁ he,he,cos_pi,sin_pi,zero_mul,add_zero,neg_one_mul,neg_one_mul,neg_neg]
    exact hs
  have hc : Continuous (fun s : ℝ => cos a * (d*s) + sin a * δ) := by fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (by rw [mul_zero,mul_zero,zero_add]; exact mul_pos (sin_pos_of_pos_of_lt_pi h h') hδ))

private theorem sector_band {ψ : Plane → ℝ} (hc : HasCompactSupport ψ) (hs : ∀ p ∈ tsupport ψ, 0 < p 1)
    (ha : 0 ≤ a) (hb : b ∈ Ioo 0 π) (hab : a+b ≤ π) :
    ∃ d : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Point 2, |y 0 - d*s| < ε → (event y).2 ∈ tsupport ψ →
        (tiltMatrix a *ᵥ y) ∈ tiltSector b := by
  obtain ⟨δ,hδ,hg⟩ := plane_gap hc hs
  let d : ℝ := if a = 0 then 1 else -1
  have h₀ : a ∈ Icc 0 π := ⟨ha,by linarith only [hb.1,hab]⟩
  have h₁ : a+b ∈ Icc 0 π := ⟨add_nonneg ha hb.1.le,hab⟩
  have e₀ := inside_eventually (d := d) hδ h₀ (fun h => ite_eq_left h)
    (fun h => ite_eq_right (h.trans_ne pi_ne_zero))
  have e₁ := inside_eventually (d := d) hδ h₁ (fun h => False.elim (by linarith only [h,ha,hb.1]))
    (fun h => ite_eq_right (by linarith only [h,hb.2]))
  refine ⟨d,?_⟩
  filter_upwards [e₀,e₁] with s h₀' h₁'
  let E (θ : ℝ) := {u : ℝ | 0 < cos θ * u + sin θ * δ}
  have ho (θ : ℝ) : IsOpen (E θ) := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (((ho a).inter (ho (a+b))).mem_nhds
    (x := d*s) ⟨h₀',h₁'⟩)
  refine ⟨ε,hε,fun y hy hp => ?_⟩
  have hh := he (show y 0 ∈ Metric.ball (d*s) ε by rwa [Metric.mem_ball,Real.dist_eq])
  have hh' (θ : ℝ) (ht : θ ∈ Icc 0 π) (h : y 0 ∈ E θ) : 0 < (tiltMatrix θ *ᵥ y) 0 := by
    rw [tiltMatrix_zero]
    exact (show 0 < cos θ * y 0 + sin θ * δ from h).trans_le
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (show δ ≤ y 2 from hg _ hp)
        (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)))
  refine ⟨hh' _ h₀ hh.1,?_⟩
  rw [tiltMatrix_tilt,add_comm b]
  exact hh' _ h₁ hh.2

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {ψ : Plane → ℝ} {X : Field 2 → ℝ}

/-- Open-sector measurability includes traces on its two boundary rays. -/
theorem SlabReading.inside (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (w : SlabReading hm ψ X) (hs : ∀ p ∈ tsupport ψ, 0 < p 1)
    (ha : 0 ≤ a) (hb : b ∈ Ioo 0 π) (hab : a+b ≤ π) :
    AEStronglyMeasurable[info (tiltSector b)] (X ∘ tiltField a) Q.toMeasure := by
  let D := {y : Point 2 | (tiltMatrix a *ᵥ y) ∈ tiltSector b}
  obtain ⟨d,hd⟩ := sector_band w.compact hs ha hb hab
  obtain ⟨g,hg,he⟩ := w.on_side hν hS hp hQ (D := D) hd
  exact ⟨_,hg.comp_measurable (tiltField_info (D := D) (θ := a) fun _ h => h),
    (tilt_preserving hν hS hp hQ a).quasiMeasurePreserving.ae_eq_comp he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
