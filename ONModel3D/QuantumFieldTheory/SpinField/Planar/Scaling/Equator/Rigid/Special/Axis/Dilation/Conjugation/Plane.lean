module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net

/-! Complex conjugation on the physical Hilbert space of the lattice plane.
It fixes the vacuum, preserves the algebra of every plane region and
reverses real time. Its fixed vectors are the real part of the space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality

open Equator.Loop.Time.Light Equator.Loop.Time.Light.Plane Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Recover
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Filter MeasureTheory StatisticalMechanics
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped ComplexConjugate InnerProductSpace

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem push_adjoint (J : Conjugation H) (A : H →L[ℂ] H) (x : H) :
    J.act (star A x) = star (J.push A) (J.act x) := by
  rw [← J.push_star, J.push_apply, J.twice]

end Abstract

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

/-- Conjugation of the heated vectors of the lattice layers. -/
def heated : Conjugation ((clock hν t).regular V) := regular V (clock_reverses hν t)

theorem heated_ground : (heated hν).act (ground hν hv ht) = ground hν hv ht := by
  apply Subtype.ext
  change limitAct layer V (vector V Wave.state) = vector V Wave.state
  rw [limit_vector]
  exact congrArg (vector V) (Subtype.ext (funext state_real))

theorem heated_compress (X : operators Wave.Layer) :
    (heated hν (V := V) (t := t)).push ((clock hν t).compress V X) =
      (clock hν t).compress V (push layer X) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [Conjugation.push_apply]
  have h := regular_compress V (clock_reverses hν t) X ((heated hν).act x)
  rwa [show (regular V (clock_reverses hν t)).act ((heated hν).act x) = x from
    (heated hν).twice x] at h

theorem push_readings {X : operators Wave.Layer} (hX : X ∈ readings V t) :
    push layer X ∈ readings V t := by
  obtain ⟨P,hP,hX⟩ := hX
  exact ⟨P,hP,push_on hX⟩

theorem heated_physical (x : (clock hν t).regular V) (hx : x ∈ Plane.physical hν hv ht) :
    (heated hν).act x ∈ Plane.physical hν hv ht := by
  have hs : Plane.physical hν hv ht ≤ pull (heated hν) (Plane.physical hν hv ht) := by
    refine Sector.minimal _ _ _ _ (pull_closed _ (physical_closed hν hv ht)) ?_ (fun u x hx => ?_)
      (fun X hX x hx => ?_) (fun X hX x hx => ?_)
    · change (heated hν).act (ground hν hv ht) ∈ Plane.physical hν hv ht
      rw [heated_ground]
      exact ground_physical hν hv ht
    · change (heated hν).act ((clock hν t).dynamics V (u:ℂ) x) ∈ Plane.physical hν hv ht
      have h := regular_dynamics V (clock_reverses hν t) (z := (u:ℂ)) (by simp) x
      rw [Complex.conj_ofReal, ← Complex.ofReal_neg] at h
      change (heated hν).act _ = _ at h
      rw [h]
      exact time_physical hν hv ht (-u) hx
    · change (heated hν).act ((clock hν t).compress V X x) ∈ Plane.physical hν hv ht
      have h := regular_compress V (clock_reverses hν t) X x
      change (heated hν).act _ = _ at h
      rw [h]
      exact Sector.compress_mem _ _ _ _ (push_readings hX) hx
    · change (heated hν).act (star ((clock hν t).compress V X) x) ∈ Plane.physical hν hv ht
      rw [push_adjoint, heated_compress]
      exact Sector.adjoint_mem _ _ _ _ (push_readings hX) hx
  exact hs hx

/-- Complex conjugation of the physical Hilbert space. -/
def plane : Conjugation (Hilbert hν hv ht) :=
  (restrict (heated hν) (Plane.physical hν hv ht) (heated_physical hν hv ht) :
    Conjugation (Plane.physical hν hv ht))

theorem inject_plane (x : Hilbert hν hv ht) :
    inject hν hv ht ((plane hν hv ht).act x) = (heated hν).act (inject hν hv ht x) := rfl

theorem plane_origin : (plane hν hv ht).act (origin hν hv ht) = origin hν hv ht := by
  apply (inject hν hv ht).injective
  rw [inject_plane, inject_origin, heated_ground]

/-- Conjugation reverses the physical time. -/
theorem plane_time (u : ℝ) (x : Hilbert hν hv ht) :
    (plane hν hv ht).act (time hν hv ht u x) =
      time hν hv ht ((-u : ℝ) : ℂ) ((plane hν hv ht).act x) := by
  apply (inject hν hv ht).injective
  rw [inject_plane, ← inject_time hν hv ht (by simp), ← inject_time hν hv ht (by simp), inject_plane]
  have h := regular_dynamics V (clock_reverses hν t) (z := (u:ℂ)) (by simp) (inject hν hv ht x)
  rwa [Complex.conj_ofReal, ← Complex.ofReal_neg] at h

theorem plane_observe (X : operators Wave.Layer) :
    (plane hν hv ht).push (observe hν hv ht X) = observe hν hv ht (push layer X) := by
  let Θ := plane hν hv ht
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [Conjugation.push_apply, ← Θ.twice y]
  change ⟪Θ.act (Θ.act y), Θ.act (observe hν hv ht X (Θ.act x))⟫_ℂ = _
  rw [Θ.inner_eq, ← inner_conj_symm, Plane.observe, Plane.observe, pullback_inner, pullback_inner,
    inner_conj_symm, ← (heated hν).inner_eq, inject_plane, inject_plane, ← heated_compress,
    Conjugation.push_apply, inject_plane]
  rfl

/-- Conjugation preserves the algebra of every plane region. -/
theorem plane_net (D : Set ℂ) :
    (plane hν hv ht).image (localNet hν hv ht D) = localNet hν hv ht D := by
  have hle : localNet hν hv ht D ≤ (plane hν hv ht).image (localNet hν hv ht D) := by
    refine (localNet_le hν hv ht).mpr fun P X hP hX => ?_
    rw [Conjugation.mem_image, plane_observe]
    exact observe_mem hν hv ht hP (push_on hX)
  refine le_antisymm (fun X hX => ?_) hle
  have h := hle ((plane hν hv ht).mem_image.mp hX)
  rwa [Conjugation.mem_image, Conjugation.push_twice] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality
end
