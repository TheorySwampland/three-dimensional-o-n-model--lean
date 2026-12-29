module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Split

/-! Sum the stable powers on the symmetric subspace. The lift of the
ordinary block step and the symmetry projection are bounded on L².
The cubic reading itself only has to be controlled by a finite layer
bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference Meet.Reading Meet.Reading.Orbit
open LocalTest (regular)
open Meet.Restart.Layer (advance advance_apply translate)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : E →ₗ[ℝ] V} {P : Module.End ℝ E}
    {I : E →ₗ[ℝ] regular hk} {C : regular hk →ₗ[ℝ] E}

def Extends (P : Module.End ℝ (regular hk)) : Prop :=
  ∃ T : Hilbert q →L[ℝ] Hilbert q, ∀ x, T x.val = (P x).val

theorem extends_advance (hh : Homogeneous q) (e : Estimates hk) : Extends (advance hh e) := by
  refine ⟨∑ u ∈ box m, (Orbit.step hk).comp (translate hh u),fun x => ?_⟩
  rw [_root_.sum_apply,advance_apply]
  rfl

theorem Extends.compose {P Q : Module.End ℝ (regular hk)} (h : Extends P) (g : Extends Q) :
    Extends (P.comp Q) := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨S,hS⟩ := g
  exact ⟨T.comp S,fun x => (congrArg T (hS x)).trans (hT (Q x))⟩

theorem Extends.sum {P : Module.End ℝ (regular hk)} (h : Extends P)
    {f : ℕ → regular hk} (hf : Absolute f) :
    HasSum (fun n => (P (f n)).val) (P hf.total).val := by
  obtain ⟨T,hT⟩ := h
  simp_rw [← hT]
  exact T.hasSum hf.sum

theorem stable (hI : ∀ x, C (I x) = x) (hC : Extends (I.comp C))
    (hP : Extends (I.comp (P.comp C))) (hJ : Controlled (J.comp C))
    (hj : ∀ x, J (P x) = J x) (x : E) (hx : J x = 0)
    (ha : Absolute fun n : ℕ => I ((P^n) x)) :
    ∃ y, J y = 0 ∧ y - P y = x := by
  have hz (n : ℕ) : J ((P^n) x) = 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,hj,ih]
  refine ⟨C ha.total,ha.killed hJ (fun n => by rw [LinearMap.comp_apply,hI,hz]),?_⟩
  have he : I (C ha.total) = ha.total := by
    apply Subtype.ext
    exact (hC.sum ha).unique (ha.sum.congr_fun fun n => by rw [LinearMap.comp_apply,hI])
  have ht : (I (P (C ha.total))).val = ∑' n : ℕ, (I ((P^(n+1)) x)).val := by
    refine (hP.sum ha).tsum_eq.symm.trans (tsum_congr fun n => ?_)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hI,pow_succ',mul_apply_eq_comp]
  apply Function.LeftInverse.injective (show Function.LeftInverse C I from hI)
  rw [map_sub,he]
  apply Subtype.ext
  rw [Submodule.coe_sub,ht,← ha.sum.tsum_eq,ha.summable.tsum_eq_zero_add,add_sub_cancel_right]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
