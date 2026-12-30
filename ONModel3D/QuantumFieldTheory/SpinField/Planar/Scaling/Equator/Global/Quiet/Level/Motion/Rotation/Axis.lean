module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Result

/-! A single physical rotation of the plane fixes all source
strengths at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Rigid.Special.Axis
open Equator.Loop.Time
open Planar.Recovery.Plane.Cone.Physical (translation_vacuum)
open Light.Plane (nested_le)
open Selection.Speed (spacing)
open UniqueCFT.Cap (rotate)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Pulse (develop isOpen_develop)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

def Axial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ a : ℂ, ‖a‖ = 1 → ∃ u : Motion H, u G.vacuum = G.vacuum ∧ (∀ T, u (ξ T) = ξ T) ∧
    ∀ A : Set ℂ, IsOpen A → conjugate u (planeNet G.net A) = planeNet G.net ((a * ·) '' A)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem axial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Axial G ξ) := by
  intro hP Δ hs _ t ht hl hz U hu W hW ρ hρ x X r ha G K _ _ a ha'
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  obtain ⟨θ,hθ⟩ : ∃ θ : ℝ, (Circle.exp (-θ) : ℂ) = a := by
    let v : Circle := ⟨a,mem_sphere_zero_iff_norm.mpr ha'⟩
    exact ⟨-Complex.arg v,by rw [neg_neg,Circle.exp_arg]⟩
  subst a
  obtain ⟨M,Y,hM,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  let g := Trace.actual_grid hν hS ha hl hz hu hW ht he
  obtain ⟨D,I,-,hL,-,-,N,hN⟩ := MagneticNet.on_grid r hν hS ha hl hu hW ht he
    g.generation.generated g.cyclic hp hM hr had hA hw
  have hv := translation_vacuum hν hW (ht.mono_left hu)
  have hb := (MagneticNet.Null.translate g.covariant hv
    (MagneticNet.Null.spectrum hν hW (ht.mono_left hu))).1
  obtain ⟨V,R,hV,hR,hJ⟩ := exists_rotation D hA hw hM hL (MagneticNet.Swap.implements g)
    (LinearIsometryEquiv.ext (Equator.Loop.Time.Lower.Symmetry.Flip.swap.shift_twice hν hW
      (ht.mono_left hu))) (fun r hr => by
      refine ⟨?_,hb r hr,K.boost_image r hr,fun _ => Turn.isOpen_boost_image hr⟩
      have h := unitary_vacuum g.surface.base.1 g.surface.base.2 (Real.log r)
      rwa [← boostAt_eq g.surface.base] at h) θ
  refine ⟨V,hV.vacuum,fun T => ?_,fun B ho => ?_⟩
  · let h := turn_keeps hν hS hp hP θ
    obtain ⟨e,hx⟩ := MagneticNet.magnetic_surjective r hν hS ha hl hz hu (nested_le U hW) ht he
      hp hP hM N hr had hw I hN (Sphere.source hν hS hp hP hs T)
    have hf := sector_turn r hν hS ha hl hz hu (nested_le U hW) ht he hp hP hM N hr had hw I hN h hR e
    rw [hx,source_turn h hν hS hp hP hs T] at hf
    let j := Planar.Recovery.Plane.Embedding.j r hν hS ha hl hz hu (nested_le U hW) ht he
    change V (j (Sphere.source hν hS hp hP hs T)) = j (Sphere.source hν hS hp hP hs T)
    conv_rhs => rw [hf]
    rw [← hx]
    exact (hJ e).symm
  · let b := Circle.exp (-θ)
    have ht : rotate θ '' develop B = develop (rotation b '' B) := by
      have h := develop_turn b (rotation b '' B)
      rw [Set.preimage_image_eq _ (rotation b).injective] at h
      exact h
    change conjugate V (planeNet G.net B) = planeNet G.net (rotation b '' B)
    have hbo : IsOpen (rotation b '' B) := (rotation b).toHomeomorph.isOpenMap B ho
    rw [planeNet_open _ ho,planeNet_open _ hbo]
    exact (hV.image _ (isOpen_develop ho)).trans (congrArg G.net.alg ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation
