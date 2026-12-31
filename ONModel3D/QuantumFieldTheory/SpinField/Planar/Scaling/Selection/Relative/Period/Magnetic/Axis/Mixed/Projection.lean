module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Tail.Decay
public import UniqueCFT.Analysis.Rigidity.Ward.Ascent

/-! A projection at the extra slot preserves the Ward equation if it commutes
with the rate. Only this slot needs a nilpotent rate at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open UniqueCFT.Rigidity.Ward (Kernel WardLaw Joint Slots TailKernel RegularKernel slot drive)
open UniqueCFT.Rigidity.Profile (Config separation)
open Finset

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} (P : E →L[ℝ] E) {K : UniqueCFT.Rigidity.Ward.Kernel (Option ι) E V}

def select (j : Option ι) : E →L[ℝ] E := j.elim P (fun _ => 1)

def trim : (Option ι → E) →L[ℝ] (Option ι → E) :=
  ContinuousLinearMap.pi fun i => (select P i).comp (ContinuousLinearMap.proj i)

def restricted (K : UniqueCFT.Rigidity.Ward.Kernel (Option ι) E V) : UniqueCFT.Rigidity.Ward.Kernel (Option ι) E V := fun x v => K x (trim P v)

omit [Fintype ι] in
theorem trim_update (v : Option ι → E) (i : Option ι) (x : E) :
    trim P (Function.update v i x) = Function.update (trim P v) i (select P i x) := by
  funext j
  change select P j (Function.update v i x j) = _
  by_cases he : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne he,Function.update_of_ne he]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem trim_fixed (v : Option ι → E) (hv : P (v none) = v none) : trim P v = v := by
  funext j
  cases j with
  | none => exact hv
  | some i => rfl

omit [Fintype ι] in
theorem restrict_slots {x : UniqueCFT.Rigidity.Profile.Config (Option ι)} (h : Slots K x) : Slots (restricted P K) x := by
  constructor
  · intro v i y z
    simp only [restricted,trim_update,map_add,h.add]
  · intro v i c y
    simp only [restricted,trim_update,map_smul,h.smul]

theorem restrict_ward [Nontrivial ι] (hp : ∀ x, P (D x) = D (P x)) (hk : WardLaw D K) :
    WardLaw D (restricted P K) := by
  intro x hx Y v
  have h (i) : trim P (slot D v i) = slot D (trim P v) i := by
    rw [slot,slot,trim_update]
    refine congrArg (Function.update (trim P v) i) ?_
    cases i with
    | none => exact hp _
    | some j => rfl
  have he : drive Y D (restricted P K) x v = drive Y D K x (trim P v) := by
    simp only [drive,restricted,h]
  rw [he]
  exact hk x hx Y (trim P v)

theorem restrict_regular [Nontrivial ι] (hk : RegularKernel K) : RegularKernel (restricted P K) :=
  fun v => hk (trim P v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
