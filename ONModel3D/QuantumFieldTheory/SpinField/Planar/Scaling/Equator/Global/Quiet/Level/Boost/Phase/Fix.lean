module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Split

/-! Time-zero phases preserve the net and have identical action on a disk where their smearing functions coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane (space project vacuum)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone planeNet_open planeNet_local)
open Fold (op)
open Tangent (symbol)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {G : Ground H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {U V : Motion H} {A B : H →L[ℂ] H} {F L : Field 2 → ℂ} {f : Field 2 → ℝ}
    {s t : ℝ}
local notation "𝓜" => planeNet G.net

open Critical.Rotation (Plane)
open Rigid.Special.Axis.Transfer (planeComplex)
open Equator.Loop.Time.Light.Plane (rectangle)
open scoped ContDiff

variable {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ : ℝ}
    {ψ χ : Plane → ℝ} {x y : Lp ℝ 2 Q.toMeasure} {D E : Set ℂ}

open Stride (Agree)
open Metric
open UniqueCFT.Entropy.Pulse (interior_development)
open UniqueCFT.Geometry.Pulse (develop isOpen_develop)

theorem HasPhase.pair (p : HasPhase j x s (𝓜 D) U)
    (q : HasPhase j y s (𝓜 E) V) :
    HasPhase j (x+y) s (𝓜 (D ∪ E)) (U*V) :=
  (p.mono (planeNet_monotone _ subset_union_left)).mul
    (q.mono (planeNet_monotone _ subset_union_right))

theorem commute (h : op U ∈ M.commutant) (A : H →L[ℂ] H) (hA : A ∈ M) :
    U.conjStarAlgEquiv A = A := away h A hA

namespace Data

variable (d : Data G j hm c Δ) {W : Set ℂ}

include d

theorem restrict (p : RayReading hm c ψ x) (U₀ : HasPhase j x s (𝓜 W) U)
    (hw : Bornology.IsBounded W) (ho : IsOpen D)
    (hk : IsCompact (closure E)) (hh : closure E ⊆ D) :
    conjugate U (𝓜 E) ≤ 𝓜 D := by
  obtain ⟨g,z,hz,hD,hE⟩ := d.remove p ho hk hh
  have h₁ := Radial.sub d.unit d.reads p hz
  obtain ⟨_,a,-⟩ := id h₁
  obtain ⟨R,hR⟩ := (IsCompact.image a.compact coordinates).isBounded.subset_ball 0
  have hb : Bornology.IsBounded (ball (0:ℂ) R ∩ D) := isBounded_ball.subset inter_subset_left
  obtain ⟨V,hV⟩ := d.screen (isOpen_ball.inter ho) hb h₁ (subset_inter hR hD) s
  obtain ⟨J,Z,hJ,hZ,hc⟩ := d.distant hz hE s
  have he := hV.pair hZ
  rw [sub_add_cancel] at he
  rw [U₀.unique he d.vacuum_eq hw (hb.union hJ),conjugate_mul]
  have hq : conjugate Z (𝓜 E) ≤ 𝓜 E := by
    intro B hB
    obtain ⟨P,rfl⟩ := Z.conjStarAlgEquiv.surjective B
    change Z.conjStarAlgEquiv P ∈ conjugate Z (𝓜 E) at hB
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply] at hB
    change Z.conjStarAlgEquiv P ∈ 𝓜 E
    rwa [commute hc _ hB]
  exact (conjugate_mono V (hq.trans (planeNet_monotone _ (subset_closure.trans hh)))).trans
    (hV.mono (planeNet_monotone _ inter_subset_right)).inner

theorem into (p : RayReading hm c ψ x) (U₀ : HasPhase j x s (𝓜 W) U)
    (hw : Bornology.IsBounded W) (ho : IsOpen D) : conjugate U (𝓜 D) ≤ 𝓜 D := by
  rw [conjugate_le]
  conv_lhs => rw [planeNet_open _ ho]
  apply G.net.generate _ _ (isOpen_develop ho)
  intro q hq
  obtain ⟨E,hE,hK,hD,hq'⟩ := interior_development ho isCompact_singleton (singleton_subset_iff.mpr hq)
  refine ⟨develop E,isOpen_develop hE,hq' (mem_singleton q),?_⟩
  rw [← planeNet_open _ hE,← conjugate_le]
  exact d.restrict p U₀ hw ho hK hD

theorem fixed (p : RayReading hm c ψ x) (U₀ : HasPhase j x s (𝓜 W) U)
    (hw : Bornology.IsBounded W) (ho : IsOpen D) : conjugate U (𝓜 D) = 𝓜 D := by
  refine le_antisymm (d.into p U₀ hw ho) ?_
  simpa only [inv_inv] using conjugate_le.mp (d.into p U₀.inv hw ho)

theorem agree (p : RayReading hm c ψ x) (q : RayReading hm c χ y)
    (hU : HasPhase j x s (𝓜 D) U) (hV : HasPhase j y s (𝓜 E) V)
    (hd : Bornology.IsBounded D) (he : Bornology.IsBounded E)
    (h : Disjoint (planeComplex '' tsupport (ψ-χ)) (closure W)) :
    Agree U V (𝓜 W) := by
  obtain ⟨J,Z,hJ,hZ,hc⟩ := d.distant (Radial.sub d.unit d.reads p q) h s
  have hh := hV.pair hZ
  rw [add_sub_cancel] at hh
  rw [hU.unique hh d.vacuum_eq hd (he.union hJ)]
  intro P hP
  exact congrArg V.conjStarAlgEquiv (commute hc _ hP)

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
