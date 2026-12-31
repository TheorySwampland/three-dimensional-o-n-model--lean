module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Affine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The even comparison on every closed scalar sector is
superlinear for a magnetic scaling dimension above one half.
All moment bounds used here refer to the original field law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical Filter MeasureTheory NonGaussian Set
open Cap.Scalar (Test Quadrant normalized)
open Level.Even.Sign (antipode)
open Planar.Recovery.Plane (future mirror_preserving space)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cayley (curve original)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {c Δ s B : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (d : Scalar.Law Q c Δ) (k : Keeps Q antipode)

include hν hS hp hQ

theorem upper (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧ ∀ a : Test Q c,
    ‖reading d.unit a.f‖ ≤ B → ‖Scalar.part k a.wave‖ ≤ C * Quarter.reflection (reading d.unit a.f) := by
  obtain ⟨C,hC,h⟩ := Level.Even.centered hν hS hp hQ d.unit d.regular hB
  refine ⟨C,hC,fun a ha => ?_⟩
  have he := reading_ae d.unit a.f
  have hx := a.finite.ae_eq (he.symm.fun_comp Real.exp)
  have hy := (negative k a).ae_eq (he.symm.fun_comp (fun t => Real.exp (-t)))
  have ht := h (Level.Even.positive_reading d.unit a.positive) ha
    ((a.measurable (D := future) a.inside.2).aestronglyMeasurable.congr he.symm) hx hy
  have hm : (∫ w, Real.cosh (reading d.unit a.f w) ∂Q.toMeasure) = mean a :=
    integral_congr_ae (he.fun_comp Real.cosh)
  rw [expVector_congr hx a.finite he,expVector_congr hy (negative k a)
    (he.fun_comp Neg.neg),hm,minus k a] at ht
  rw [Scalar.part,moment k a]
  exact ht

theorem mild (hΔ : 0 < Δ) (a : Quadrant Q c) :
    Gap.Mild (normalized d k a) (2*Δ) := by
  obtain ⟨C,hC,h⟩ := upper hν hS hp hQ d k (show 0 < ‖reading d.unit (original d a).f‖+1 by positivity)
  obtain ⟨_,_,hl⟩ := hQ
  obtain ⟨D,hd⟩ := bound d (mirror_preserving hν hS hl) hΔ a
  refine ⟨C*D,fun t ht => ?_⟩
  rw [mul_assoc]
  exact (h (curve d a t).val ((size d a ht).trans_le (le_add_of_nonneg_right zero_le_one))).trans
    (mul_le_mul_of_nonneg_left (hd t ht) hC.le)

theorem bounds (hΔ : 0 < Δ) : Scalar.Bounds d k (2*Δ) :=
  ⟨mild hν hS hp hQ d k hΔ,mirror k hν hS hp hQ d⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {j : space Q →ₗᵢ[ℂ] H}

theorem sector (hΔ : Δ ∈ Ioc (1/2:ℝ) 1)
    (g : Scalar.Placement G j U d k) (hs : 0 < s)
    (m : Seamless (placed (planeNet G.net) s)) (hΩ : ‖G.vacuum‖ = 1) (hu : U G.vacuum = G.vacuum)
    (hm : ∀ E, conjugate U (planeNet G.net E) = planeNet G.net E) :
    Gap.Sector (placed (planeNet G.net) s) G.vacuum U (Scalar.generated (Scalar.generators j c)) (2*Δ) :=
  g.sector hs m hΩ hu hm (by linarith only [hΔ.1]) (by linarith only [hΔ.2])
    (bounds hν hS hp hQ d k (by linarith only [hΔ.1]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm
