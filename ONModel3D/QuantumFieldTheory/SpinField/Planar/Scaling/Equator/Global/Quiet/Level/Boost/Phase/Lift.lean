module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Tangent.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Smooth

/-! A phase lift acts by multiplication on projected readings. The cyclic complement determines all products of such operators. -/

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


def Acts (j : space Q →ₗᵢ[ℂ] H) (F : Field 2 → ℂ) (B : H →L[ℂ] H) : Prop :=
  ∀ Y : Lp ℂ 2 Q.toMeasure, ∃ Z : Lp ℂ 2 Q.toMeasure,
    ⇑Z =ᵐ[Q.toMeasure] (fun w => F w * Y w) ∧ B (j (project Q Y)) = j (project Q Z)

namespace Acts

omit [CompleteSpace H] in
theorem get (h : Acts j F A) (Y Z : Lp ℂ 2 Q.toMeasure)
    (hz : ⇑Z =ᵐ[Q.toMeasure] fun w => F w * Y w) :
    A (j (project Q Y)) = j (project Q Z) := by
  obtain ⟨P,hp,he⟩ := h Y
  rw [← show P = Z from Lp.ext (hp.trans hz.symm)]
  exact he

omit [CompleteSpace H] in
theorem congr (h : Acts j F A) (he : F =ᵐ[Q.toMeasure] L) : Acts j L A := by
  intro Y
  obtain ⟨Z,hz,hp⟩ := h Y
  exact ⟨Z,hz.trans (he.mono fun _ h => congrArg (· * _) h),hp⟩

omit [CompleteSpace H] in
theorem add (h : Acts j F A) (k : Acts j L B) : Acts j (fun w => F w + L w) (A+B) := by
  intro Y
  obtain ⟨Z,hz,he⟩ := h Y
  obtain ⟨W,hw,hf⟩ := k Y
  refine ⟨Z+W,?_,by rw [_root_.add_apply,he,hf,map_add,map_add]⟩
  filter_upwards [Lp.coeFn_add Z W,hz,hw] with w hl h₁ h₂
  rw [hl,Pi.add_apply,h₁,h₂,add_mul]

omit [CompleteSpace H] in
theorem scale (c : ℂ) (h : Acts j F A) : Acts j (fun w => c * F w) (c • A) := by
  intro Y
  obtain ⟨Z,hz,he⟩ := h Y
  refine ⟨c • Z,?_,by rw [_root_.smul_apply,he,map_smul,map_smul]⟩
  filter_upwards [Lp.coeFn_smul c Z,hz] with w hl h₁
  rw [hl,Pi.smul_apply,h₁,smul_eq_mul,mul_assoc]

omit [CompleteSpace H] in
theorem mul (h : Acts j F A) (k : Acts j L B) : Acts j (fun w => F w * L w) (A*B) := by
  intro Y
  obtain ⟨Z,hz,he⟩ := k Y
  obtain ⟨W,hw,hf⟩ := h Z
  refine ⟨W,?_,by rw [mul_apply_eq_comp,he,hf]⟩
  filter_upwards [hz,hw] with w h₁ h₂
  rw [h₂,h₁,mul_assoc]

theorem unique (hs : UniqueCFT.Modular.Cyclic M.commutant (j (Planar.Recovery.Plane.vacuum Q)))
    (hA : A ∈ M) (hB : B ∈ M) (h : Acts j F A) (k : Acts j F B) : A = B := by
  refine Perturb.unique_vacuum hs hA hB ?_
  obtain ⟨Z,hz,he⟩ := h (Planar.Recovery.Plane.vacuum Q).val
  have hf := k.get _ _ hz
  rw [show project Q (Planar.Recovery.Plane.vacuum Q).val = Planar.Recovery.Plane.vacuum Q from
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Planar.Recovery.Plane.vacuum Q)] at he hf
  exact he.trans hf.symm

omit [CompleteSpace H] in
theorem one (j : space Q →ₗᵢ[ℂ] H) : Acts j (fun _ => 1) 1 :=
  fun Y => ⟨Y,.of_forall fun _ => (one_mul _).symm,rfl⟩

end Acts

theorem lift (hs : UniqueCFT.Modular.Cyclic M.commutant (j (Planar.Recovery.Plane.vacuum Q)))
    (h₁ : Multiplier M j 1 (fun w => (F w).re)) (h₂ : Multiplier M j 1 (fun w => (F w).im))
    (hf : ∀ w, ‖F w‖ = 1) :
    ∃ U : Motion H, op U ∈ M ∧ op U⁻¹ ∈ M ∧ Acts j F (op U) ∧ Acts j (fun w => conj (F w)) (op U⁻¹) := by
  obtain ⟨P,hp,hsp,-,ha⟩ := h₁
  obtain ⟨D,hd,hsd,-,hb⟩ := h₂
  let A := P + Complex.I • D
  have hA : A ∈ M := M.add_mem hp (M.toStarSubalgebra.smul_mem hd _)
  have ha' : Acts j (fun w => ((F w).re : ℂ)) P := ha
  have hb' : Acts j (fun w => ((F w).im : ℂ)) D := hb
  have hl : Acts j F A :=
    (ha'.add (hb'.scale Complex.I)).congr (.of_forall fun w => by
      dsimp only
      rw [mul_comm Complex.I,Complex.re_add_im])
  have hr : Acts j (fun w => conj (F w)) (star A) := by
    rw [show star A = P + conj Complex.I • D by
      unfold A; rw [star_add,star_smul,hsp.star_eq,hsd.star_eq,RCLike.star_def]]
    refine (ha'.add (hb'.scale (conj Complex.I))).congr (.of_forall fun w => ?_)
    dsimp only
    conv_rhs => rw [← Complex.re_add_im (F w),map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
    rw [mul_comm (conj Complex.I)]
  have hu : A ∈ unitary (H →L[ℂ] H) := by
    have he (w : Field 2) : F w * conj (F w) = 1 := by
      rw [Complex.mul_conj,← Complex.sq_norm,hf,one_pow,Complex.ofReal_one]
    exact ⟨Acts.unique hs (M.mul_mem (show star A ∈ M from star_mem hA) hA) M.one_mem
      ((hr.mul hl).congr (.of_forall fun w => (mul_comm _ _).trans (he w))) (Acts.one j),
      Acts.unique hs (M.mul_mem hA (show star A ∈ M from star_mem hA)) M.one_mem
        ((hl.mul hr).congr (.of_forall he)) (Acts.one j)⟩
  exact ⟨Unitary.linearIsometryEquiv ⟨A,hu⟩,hA,star_mem hA,hl,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
