module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed

/-! Support of a normal graph measure can be expressed by annihilation of
tests vanishing on the support. This also treats signed and centered inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

def Carried (P : Graph → Prop) (v : N Graph) : Prop :=
  ∀ T : Table.Map Graph, (∀ g, P g → T g = 0) → N.eval _ v T = 0

variable {P Q : Graph → Prop} {v w : N Graph}

theorem Carried.zero (P : Graph → Prop) : Carried P 0 := by
  intro T _
  rw [map_zero]
  rfl

theorem Carried.add (h : Carried P v) (h' : Carried P w) : Carried P (v+w) := by
  intro T ht
  rw [map_add,_root_.add_apply,h T ht,h' T ht,add_zero]

theorem Carried.smul (h : Carried P v) (r : ℝ) : Carried P (r • v) := by
  intro T ht
  rw [map_smul,_root_.smul_apply,h T ht,smul_zero]

theorem Carried.sub (h : Carried P v) (h' : Carried P w) : Carried P (v-w) := by
  intro T ht
  rw [map_sub,_root_.sub_apply,h T ht,h' T ht,sub_self]

theorem Carried.mono (h : Carried P v) (h' : ∀ g, P g → Q g) : Carried Q v :=
  fun T ht => h T fun g hg => ht g (h' g hg)

theorem Carried.raw (M : Model F) (s : ℝ) {g : Graph} (h : P g) : Carried P (M.raw s g) :=
  Carried.smul (show Carried P (N.dirac g) from fun _ ht => ht g h) _

theorem Carried.kill (hv : Carried P v) (M : Model F) (s : ℝ)
    {f : N Graph → ℝ} (hf : Tested f) (h : ∀ g, P g → f (M.raw s g) = 0) :
    f v = 0 := by
  obtain ⟨T,hT⟩ := hf
  rw [hT]
  refine hv T fun g hg => ?_
  have he := h g hg
  rw [hT,Model.raw,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at he
  exact (mul_eq_zero.mp he).resolve_left (M.price_pos s g).ne'

theorem Carried.exchange (hv : Carried P v) (M : Model F) (s : ℝ)
    {f g : N Graph → ℝ} (hf : Tested f) (hg : Tested g)
    (h : ∀ x, P x → f (M.raw s x) = g (M.raw s x)) :
    f v = g v :=
  sub_eq_zero.mp (hv.kill M s (hf.sub hg) fun x hx => sub_eq_zero.mpr (h x hx))

theorem Carried.push (hv : Carried P v) (M : Model F) (s : ℝ)
    {f : N Graph → N Graph} (hf : Pulls f)
    (h : ∀ g, P g → Carried Q (f (M.raw s g))) : Carried Q (f v) :=
  fun T ht => hv.kill M s (hf T) fun g hg => h g hg T ht

theorem Carried.forget {I : Type} (M : Model F) (p : I → Atlas.Space) (s : ℝ)
    (S : Finset I) (z : M.support p s S) :
    Carried (M.Valid p s S) (M.forget p s S z) := by
  intro T ht
  rw [Model.forget,N.eval_reindex]
  have h : N.pre Subtype.val (measurable_subtypeVal (p := M.Valid p s S)) T = 0 := by
    apply Table.ext
    intro x
    rw [N.pre_apply,ht _ x.property]
    rfl
  rw [h,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
