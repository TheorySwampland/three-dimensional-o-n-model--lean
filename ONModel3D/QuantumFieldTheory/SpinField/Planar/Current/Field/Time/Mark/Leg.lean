module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Ghost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue
import Mathlib.Tactic.Abel

/-! Exchange at a specified physical or field label. The two lists
retain their multiplicities. In relative coordinates a field label
contributes the constant character, but it still counts as an end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm

variable {V E : Type}

def endCharge : Option V → Charge V
  | none => 1
  | some x => evaluation x

def charges (L : List (Option V)) := (L.map endCharge).prod

theorem charges_nil : charges ([] : List (Option V)) = 1 := rfl

theorem charges_cons (a : Option V) (L : List (Option V)) :
    charges (a :: L) = endCharge a * charges L := rfl

theorem charges_map (L : List V) : charges (L.map some) = labels L := by
  induction L with
  | nil => rfl
  | cons x L h => rw [List.map_cons,charges_cons,h]; rfl

theorem charges_append (L T : List (Option V)) : charges (L ++ T) = charges L * charges T := by
  rw [charges,List.map_append,List.prod_append]; rfl

theorem legSum_append {I : Type} (L T : List I) (f : I → ℝ) :
    legSum (L ++ T) f = legSum L f + legSum T f := by
  rw [legSum,List.map_append,List.sum_append]; rfl

private def attached : Charge V →* Charge (Option V) where
  toFun p := p.comp
    { toMonoidHom := Rotor.relative V
      continuous_toFun := Rotor.continuous_relative V }
  map_one' := DFunLike.ext _ _ fun _ => rfl
  map_mul' := fun _ _ => DFunLike.ext _ _ fun _ => rfl

private theorem attached_end (a : Option V) :
    attached (endCharge a) = evaluation a / evaluation none := by
  cases a
  · rw [endCharge,map_one,div_self']
  · exact DFunLike.ext _ _ fun _ => rfl

private theorem attached_list (L : List (Option V)) :
    attached (charges L) = labels L / evaluation none ^ L.length := by
  induction L with
  | nil => simp [charges_nil]
  | cons a L h =>
    rw [charges_cons,map_mul,attached_end,h,div_mul_div_comm,labels_cons,
      List.length_cons,pow_succ']

variable [Fintype V] [Fintype E] (R : Rotor V E)

private theorem attached_read (p : Charge V) :
    fourier R.graph.charge R.graph.coupling (attached p) = R.read p :=
  Ghost.read R _ _ fun _ => rfl

theorem read_inv (p : Charge V) : R.read p⁻¹ = R.read p :=
  XY.Current.fourier_inv _ _ _

theorem read_one : R.read 1 = 1 := fourier_one _ _

theorem leg (p r : Charge V) (a : Option V) (L T : List (Option V))
    (hl : T.length = L.length + 1)
    (he : p / r = endCharge a * charges L / charges T) :
    R.read p * R.read r ≤ legSum T (fun c =>
      R.read (p * endCharge c / endCharge a) * R.read (r * endCharge a / endCharge c)) := by
  have ht : attached p / attached r = evaluation a * labels L / labels T := by
    rw [← map_div,he,map_div,map_mul,attached_end,attached_list,attached_list,hl,pow_succ']
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  have h := fourier_leg R.graph R.graph.nonneg (attached p) (attached r) a L T ht
  rw [attached_read,attached_read] at h
  refine h.trans_eq (legSum_congr fun c _ => ?_)
  have hw (s : Charge V) (x y : Option V) :
      attached s * evaluation x / evaluation y =
        attached (s * endCharge x / endCharge y) := by
    rw [map_div,map_mul,attached_end,attached_end]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  rw [hw,hw,attached_read,attached_read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
end
