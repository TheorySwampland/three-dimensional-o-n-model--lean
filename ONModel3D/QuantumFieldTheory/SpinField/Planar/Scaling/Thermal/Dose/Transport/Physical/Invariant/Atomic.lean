module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Matrix
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover

/-! The indecomposable parts of the radial contraction coincide with the
joint character subspaces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}

namespace Model

variable (a : Model M D Ω J K m j)

variable {q : H →L[ℂ] H} {χ : Character (stabilizer M j)} {x y : H}

private def space (χ : Character (stabilizer M j)) : Submodule ℂ H where
  carrier := {x | Has χ x}
  zero_mem' u := by rw [map_zero,smul_zero]
  add_mem' {x y} hx hy u := by rw [map_add,hx u,hy u,smul_add]
  smul_mem' c x hx u := by rw [map_smul,hx u,smul_comm]

private theorem closed_space (χ : Character (stabilizer M j)) :
    IsClosed (space χ : Set H) := by
  change IsClosed {x | ∀ u : stabilizer M j, u.val x = χ.val u • x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_eq u.val.continuous (continuous_const.smul continuous_id)

theorem unique {ψ : Character (stabilizer M j)} (hx : x ≠ 0) (hχ : Has χ x) (hψ : Has ψ x) :
    χ = ψ :=
  Subtype.ext (funext fun u => smul_left_injective ℂ hx ((hχ u).symm.trans (hψ u)))

include a

theorem acts (hq : q ∈ D) (hx : Has χ x) : Has χ (q x) := by
  intro u
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp (a.magnetic.masa.ge hq)
    _ (a.magnetic.mem a.ambient u.property)
  change u.val (q x) = _
  exact (show u.val (q x) = q (u.val x) from DFunLike.congr_fun hc x).trans (by rw [hx,map_smul])

theorem irreducible (hq : q ∈ D) (hp : IsStarProjection q) (hc : Commute q K)
    (hx : Has χ x) (hne : x ≠ 0) (hf : q x = x) (hy : Has χ y) : q y = y := by
  by_contra hne'
  have hz : Has χ (y - q y) := (space χ).sub_mem hy (a.acts hq hy)
  obtain ⟨B,hB,X,hX,hf',hn⟩ := a.invariant_element hx hz hne
    (sub_ne_zero.mpr (Ne.symm hne'))
  have hq' : q (X (y - q y)) = 0 := by
    rw [← mul_apply_eq_comp,(a.reducing q hq hp hc B hB X hX hf').eq,
      mul_apply_eq_comp,map_sub,← mul_apply_eq_comp,hp.isIdempotentElem.eq,sub_self,map_zero]
  have he := q.adjoint_inner_left (X (y - q y)) x
  rw [show q.adjoint = q from hp.isSelfAdjoint,hf,hq',inner_zero_right] at he
  exact hn he

theorem detects (hx : x ≠ 0) : ∃ χ : Character (stabilizer M j), ∃ y, Has χ y ∧ ⟪x,y⟫_ℂ ≠ 0 := by
  by_contra! ht
  have hi : (Submodule.span ℂ (eig (stabilizer M j))).topologicalClosure ≤ (innerSL ℂ x).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (innerSL ℂ x).isClosed_ker
    intro y hy
    obtain ⟨χ,hχ⟩ := has_eig hy
    exact ht χ y hχ
  exact hx (inner_self_eq_zero.mp (show ⟪x,x⟫_ℂ = 0 from hi (a.dense x)))

theorem character (h : Heated M D P C K m) {d : ℝ} (hb : Bottom D P K x d q) :
    ∃ χ : Character (stabilizer M j), ∀ y, Has χ y ↔ q y = y := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hb.unit]; exact one_ne_zero)
  obtain ⟨χ,y,hy,hxy⟩ := a.detects hn
  let L := space χ
  let : CompleteSpace L := (closed_space χ).completeSpace_coe
  have hi {A : H →L[ℂ] H} (hA : A ∈ D) : ∀ z ∈ L, A z ∈ L := fun _ hz => a.acts hA hz
  have hP : L.starProjection ∈ D := h.masa.le (VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hz =>
    (projection_commute (N := L) (hi hz) (hi (star_mem hz))).symm)
  have hk : ∀ z ∈ L, K z ∈ L := fun z hz u => by
    rw [a.radial,show u.val z = χ.val u • z from hz u,map_smul]
  have hc : Commute L.starProjection K := projection_commute hk (by rw [h.adjoint]; exact hk)
  have hp : IsStarProjection L.starProjection :=
    ⟨L.isIdempotentElem_starProjection,isSelfAdjoint_starProjection L⟩
  have hf : L.starProjection x = x := by
    refine (hb.atom _ hP hp.isIdempotentElem hp.isSelfAdjoint hc).resolve_right fun he => hxy ?_
    have hv := L.starProjection_inner_eq_zero x y hy
    rwa [he,sub_zero] at hv
  have hx : Has χ x := Submodule.starProjection_eq_self_iff.mp hf
  refine ⟨χ,fun z => ⟨a.irreducible hb.mem ⟨hb.idem,hb.adjoint⟩ hb.commute hx hn hb.own,fun hz => ?_⟩⟩
  refine (show z ∈ L from Submodule.starProjection_eq_self_iff.mp ?_)
  have he := DFunLike.congr_fun (hb.under h hP hp hf) z
  rw [(h.central hb.mem hP).eq,mul_apply_eq_comp,hz] at he
  exact he

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
