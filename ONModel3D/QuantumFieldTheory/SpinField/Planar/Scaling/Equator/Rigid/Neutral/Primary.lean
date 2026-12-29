module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Geometric inversion on the unit-product surface is a test of a
single cluster. It can be imposed on a different unbounded set of
even orders at each such law. No comparison of two laws occurs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open Reflect (sites_lattice)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {m : ℕ} {x : Config 2 (m+m)}

theorem Surface.weight (hx : Surface x) (Δ : ℝ) : FirstZero.Ball.weight Δ x = 1 := by
  have he : FirstZero.Ball.weight Δ x = size x ^ (2*Δ) :=
    Real.finsetProd_rpow Finset.univ (fun i => radius (x i)) (fun _ _ => Real.sqrt_nonneg _) _
  rw [he,hx.2,Real.one_rpow]

theorem surface_of_conformal (hc : Conformal (Magnetic.kernel Q) Δ) (hx : Surface x) :
    entry Q (positions x) = entry Q x := by
  unfold entry Reflect.channel
  refine Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  have he : normalizedKernel Q (m+m) l (positions x) =
      FirstZero.Ball.weight Δ x * normalizedKernel Q (m+m) l x :=
    ((normalized_conformal hc) _ l x hx.1).2 hx.away
  rwa [hx.weight Δ, one_mul] at he

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
include hν hS hp

theorem primary_of_mirrors (hQ : Q ∈ clusterLaws ν S p)
    (h : ∃ᶠ m in atTop, ∀ x : Config 2 (m+m), Surface x → entry Q (positions x) = entry Q x) :
    ∃ Δ, Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  obtain ⟨d,hd⟩ := weights_of_mirrors hν hS hp hQ hu h
  obtain ⟨u,_,ht⟩ := Visible.samples hν hS hp hu hQ
  have ha : Reflect.Along (Reflect.sites ν) (fun _ => d) u (normalizedKernel Q) d :=
    ⟨tendsto_const_nhds,ht.2⟩
  refine ⟨d,hg.primary_of_tested hν hS hp hQ ?_⟩
  intro n _ hn l
  exact (((hd n hn).local hν (sites_lattice ν) ha l).unscale hu).tested hν hS hp hQ

theorem measured_iff_mirrors :
    Measured ν S p ↔ ∀ Q ∈ clusterLaws ν S p,
      ∃ᶠ m in atTop, ∀ x : Config 2 (m+m), Surface x → entry Q (positions x) = entry Q x := by
  rw [measured_iff hν hS hp]
  refine ⟨fun h Q hQ => ?_,fun h _ hQ => primary_of_mirrors hν hS hp hQ (h _ hQ)⟩
  obtain ⟨_,_,hc⟩ := h Q hQ
  exact (Eventually.of_forall fun _ _ hx => surface_of_conformal hc hx).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
