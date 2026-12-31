module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Quadrant

/-! Occupying only one open quadrant costs no vectors in the
closed span. Apply an analytic quarter turn about a sufficiently
distant axis, after pulling back the closed target of the test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Filter Real Set MeasureTheory
open UniqueCFT.Modular
open Planar.Recovery.Plane (space)
open Disk (shiftKeeps)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {j : space Q →ₗᵢ[ℂ] H} {D : Submodule ℂ H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {V : StandardSubspace H}

private theorem undo (j : space Q →ₗᵢ[ℂ] H) (x : space Q) :
    ContinuousLinearMap.adjoint j.toContinuousLinearMap (j x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact j.inner_map_map x y

theorem generate (hc : Stress.ConformalLaw Q Δ) (he : AngleReach j V ht)
    (hd : IsClosed (D : Set H)) (L : H →L[ℂ] H)
    (hi : ∀ a : Test Q c, a.Good (π/2) → L (j a.wave) ∈ D) :
    ∀ x ∈ generators j c, L x ∈ D := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨w,hw,h₀⟩ := a.far hc
  let b := (a.offset hc w).turn ht h₀
  let Z := (shiftKeeps hc (-w)).symm.act.toContinuousLinearMap
  let A := L.comp (j.toContinuousLinearMap.comp (Z.comp (ContinuousLinearMap.adjoint j.toContinuousLinearMap)))
  let K := D.comap A.toLinearMap
  have hK : IsClosed (K : Set H) := hd.preimage A.continuous
  let : CompleteSpace K := hK.completeSpace_coe
  have hk (f : Test Q c) : j f.wave ∈ K ↔ L (j (f.offset hc (-w)).wave) ∈ D := by
    change L (j (Z (ContinuousLinearMap.adjoint j.toContinuousLinearMap (j f.wave)))) ∈ D ↔ _
    rw [undo,Test.offset_wave]
    rfl
  have hb : b.Good (π/2) := (a.offset hc w).upright ht h₀
  obtain ⟨δ,hδ,hg⟩ := interval ((b.good.and (b.nearby hb)).and (eventually_lt_nhds (half_pos pi_pos)))
  have hpath := b.reach ht hb ⟨half_pos pi_pos,half_lt_self pi_pos⟩ he
  have hle := (hg δ ⟨hδ,le_rfl⟩).1.2.le
  have hu : j (b.turn ht hb).wave ∈ K := by
    refine (propagate (K := K) (U := fun t => (unitary V t).toLinearIsometry)
      (fun _ => motion_zero ..) hpath hδ hle ?_).2
    intro s hs
    obtain ⟨⟨⟨h₁,h₂⟩,_⟩,h₃⟩ := hg s ⟨hs.1,hs.2.le⟩
    exact ⟨_,(hk _).mpr (hi _ ((b.turn ht h₁).move_right hc hw (b.join ht h₁ h₂))),
      b.reach ht h₁ h₃ he⟩
  rw [show (b.turn ht hb).wave = (a.offset hc w).wave from (a.offset hc w).back ht h₀] at hu
  have hv := (hk _).mp hu
  rwa [Test.twice] at hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
