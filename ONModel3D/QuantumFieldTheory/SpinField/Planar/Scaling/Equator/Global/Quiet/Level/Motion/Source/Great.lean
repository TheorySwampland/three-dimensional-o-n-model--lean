module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale

/-! Great circles fix the entire family of spherical source states.
Reflection in the circle bisecting the upper half plane and the
radius-two disk identifies the two hemisphere algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space vacuum common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology
open Metric
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Geometry.Pulse (above)
open UniqueCFT.Entropy.Pulse (planeNet)
open Selection.Speed (spacing)

def Great {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ (w : ℂ) {s : ℝ}, 0 < s → s^2 = 4 + ‖w‖^2 →
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧ (∀ T, u (ξ T) = ξ T) ∧
      ∀ A : Set ℂ, IsOpen A → w ∉ A →
        conjugate u (planeNet G.net A) = planeNet G.net (Corner.circle w s '' A)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem great (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Great G ξ) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY w s hs h
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have hC := Corner.circles hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := (Rigid.Special.Interior.system hν hS hp hP hd hc).covariance
  obtain ⟨u,hΩ,hj,hu'⟩ := physical_reflections r hν hS ha hl hn hu hW ht he hp hd hf K hD hY hC w hs
  refine ⟨u,hΩ,fun T => ?_,hu'⟩
  have hh := hj (Sphere.source hν hS hp hP hd T)
  rw [source_fixed hd hf (common hν hS ha hl hn) hν hS hp hP w hs h T] at hh
  exact hh

theorem Great.hemisphere {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (h : Great G ξ) :
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧ (∀ T, u (ξ T) = ξ T) ∧
      conjugate u (G.net.cut 0) = planeNet G.net (ball 0 2) := by
  have he : (Real.sqrt 2 * 2)^2 = 4 + ‖pole 2‖^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Complex.sq_norm,pole,Complex.normSq_mk]
    norm_num
  obtain ⟨u,hΩ,hξ,hu⟩ := h (pole 2) (circle_pos two_pos) he
  refine ⟨u,hΩ,hξ,?_⟩
  rw [cut_plane,hu _ (show IsOpen (above 0) from isOpen_lt continuous_const Complex.continuous_im)
    (show pole 2 ∉ above 0 from not_lt.mpr (neg_nonpos.mpr (two_pos : (0:ℝ) < 2).le)),circle_above two_pos]

theorem hemisphere (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => ∃ u : Motion _, u G.vacuum = G.vacuum ∧
      (∀ T, u (ξ T) = ξ T) ∧ conjugate u (G.net.cut 0) = planeNet G.net (ball 0 2)) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (great hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY).hemisphere

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
