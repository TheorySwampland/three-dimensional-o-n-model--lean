module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Observation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Return
import Mathlib.Tactic.Linarith

/-! A centered table fixed by the half-turn has no vacuum component.
Its radial norm therefore decays at least linearly in scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical MeasureTheory Reference Meet.Reading Stress
open Stress.Insertion.Radial (flow UnitRadius)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular)
open NonGaussian (betaChi)
open Meet.Restart
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem even (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {n : ℕ}
    (x : regular v.fixed) (f : (↥(box n) → A) → ℝ)
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f)
    (hm : Layer.average v.fixed x = 0)
    (he : v.U.onTest v.fixed Annulus.Symmetry.halfTurn x = x)
    {t : ℝ} (ht : UnitRadius t) :
    ‖flow (magneticExtension (normalizedKernel Q)) Δ t ((v.cylinder f).read v.system)‖ ≤
      t * ‖x.val‖ := by
  have hΔ := (Tagged.dimension hν hS hp hQ v.system.covariance).1
  have hz : ⟪(v.cylinder f).read v.system,Shear.Positive.vacuum (normalizedKernel Q) Δ⟫ = 0 := by
    rw [Annulus.Local.vacuum,integral_mean v.actual.draw]
    change (Orbit.source v.fixed).law x.val = 0 at hm
    rw [hx,Tests.expand,map_sum] at hm
    simp only [map_smul,(Orbit.source v.fixed).law_word,smul_eq_mul] at hm
    exact hm
  have ha : Annulus.Symmetry.action v.system v.orthogonal Annulus.Symmetry.halfTurn
      ((v.cylinder f).read v.system) = (v.cylinder f).read v.system := by
    rw [← Low.rotated]
    have hg := Low.onTest v hx Annulus.Symmetry.halfTurn
    rw [he,hx] at hg
    have hf : f = f ∘ v.U.pattern Annulus.Symmetry.halfTurn n := by
      funext y
      have h := congrArg ((Orbit.source v.fixed).average (box n) y) hg
      rw [(Orbit.source v.fixed).average_expand (Finset.Subset.refl _),
        (Orbit.source v.fixed).average_expand (Finset.Subset.refl _)] at h
      exact h
    exact congrArg (fun g => (v.cylinder g).read v.system) hf.symm
  obtain ⟨w⟩ := Annulus.Symmetry.Physical.sample hν hS hp hQ v.system
  have hd := Annulus.Symmetry.Physical.Vacuum.decay v.system v.orthogonal w
    (by linarith only [hΔ]) ha hz ht
  have hu := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2
    (show 1 ≤ 2*Δ by linarith only [hΔ])
  rw [Real.rpow_one] at hu
  exact hd.trans (mul_le_mul hu ((Low.cylinder_bound (v := v) f).trans_eq
    (congrArg norm hx.symm)) (norm_nonneg _) ht.1.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
