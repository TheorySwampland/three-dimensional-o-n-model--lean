module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Step.Outer
public import UniqueCFT.Entropy.Planar.Development

/-! Split a time-zero phase into one part supported inside the larger window and one acting trivially on the smaller window. -/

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

theorem HasPhase.inv (p : HasPhase j x s M U) : HasPhase j x (-s) M U⁻¹ := by
  exact ⟨p.back,by rw [inv_inv]; exact p.mem,p.inverse,by rw [inv_inv,neg_neg]; exact p.acts⟩

theorem HasPhase.inner (p : HasPhase j x s M U) : conjugate U M ≤ M := by
  intro T hT
  obtain ⟨R,rfl⟩ := U.conjStarAlgEquiv.surjective T
  change U.conjStarAlgEquiv R ∈ conjugate U M at hT
  rw [mem_conjugate,StarAlgEquiv.symm_apply_apply] at hT
  change op U * (R * op U⁻¹) ∈ M
  exact M.mul_mem p.mem (M.mul_mem hT p.back)

theorem away (hu : op U ∈ N.commutant) : Agree U 1 N := by
  intro Z hZ
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hu Z hZ
  ext x
  obtain ⟨y,rfl⟩ := U.surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun he y).symm

namespace Data

variable (d : Data G j hm c Δ)
include d

theorem remove (p : RayReading hm c ψ x) (ho : IsOpen D)
    (hk : IsCompact (closure E)) (hh : closure E ⊆ D) :
    ∃ (g : Plane → ℝ) (y : Lp ℝ 2 Q.toMeasure), RayReading hm c g y ∧
      planeComplex '' tsupport (ψ-g) ⊆ D ∧
      Disjoint (planeComplex '' tsupport g) (closure E) := by
  obtain ⟨_,b,-⟩ := id p
  let K := (tsupport ψ) ∩ (planeComplex ⁻¹' closure E)
  have hK : IsCompact K := IsCompact.inter_right b.compact (hk.isClosed.preimage coordinates)
  let P := fun f : Plane → ℝ => tsupport f ⊆ planeComplex ⁻¹' D
  have h₀ : P 0 := by simp [P]
  have ha : ∀ u v, P u → P v → P (u+v) :=
    fun _ _ h g => (tsupport_add _ _).trans (union_subset h g)
  have hp (q) (hq : q ∈ K) : ∃ W ∈ 𝓝 q,
      ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ W → P f :=
    ⟨_,(ho.preimage coordinates).mem_nhds (hh hq.2),fun _ _ _ hs => hs⟩
  obtain ⟨g,hg,hs,hd,he⟩ := peel hK h₀ ha hp ψ b.smooth b.compact
  obtain ⟨y,hy⟩ := d.reads g hg (IsCompact.of_isClosed_subset b.compact (isClosed_tsupport _) hs)
  refine ⟨g,y,hy,image_subset_iff.mpr he,disjoint_left.mpr ?_⟩
  rintro _ ⟨q,hq,rfl⟩ hq'
  exact disjoint_left.mp hd hq ⟨hs hq,hq'⟩

theorem distant (p : RayReading hm c ψ x) (h : Disjoint (planeComplex '' tsupport ψ) (closure E))
    (s : ℝ) : ∃ D U, Bornology.IsBounded D ∧ HasPhase j x s (𝓜 D) U ∧ op U ∈ (𝓜 E).commutant := by
  obtain ⟨_,b,-⟩ := id p
  obtain ⟨R,hR⟩ := (IsCompact.image b.compact coordinates).isBounded.subset_ball 0
  have hb := isBounded_ball.subset (show ball (0:ℂ) R ∩ (closure E)ᶜ ⊆ ball 0 R from inter_subset_left)
  obtain ⟨U,hU⟩ := d.screen (isOpen_ball.inter isClosed_closure.isOpen_compl) hb p
    (subset_inter hR (disjoint_left.mp h)) s
  exact ⟨_,_,hb,hU,planeNet_local G.net G.locality (A := ball 0 R ∩ (closure E)ᶜ) (B := E) (disjoint_left.mpr
    fun _ hx hy => hx.2 (subset_closure hy)) hU.mem⟩

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
