module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A coarse observable inside the omitted box has its fine conditional mean even after the coarse exterior is disclosed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {X Y Z A : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)

def seen (c : Y → Z) (v y : Y) : ℝ := if c y = c v then 1 else 0

def Independent (K : X → Law Y) (c : Y → Z) (f : Y → ℝ) : Prop :=
  ∀ x v, (K x).mean (fun y => seen c v y * f y) =
    (K x).mean (seen c v) * (K x).mean f

theorem sum_output (c : Y → Z) (W : X → Direction) (x : X) (z : X × Y) (f : Y → ℝ) :
    (∑ y, C (jointWeight p K (x,y)) * (cylinder (c ∘ Prod.snd) z (x,y) *
        (W x * C (f y)))) =
      (C (p.mass x) * W x) * C ((K x).mean (fun y => seen c z.2 y * f y)) := by
  rw [Law.mean,map_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : cylinder (c ∘ Prod.snd) z (x,y) = C (seen c z.2 y) := by
    unfold cylinder seen
    simp only [Function.comp_apply]
    split <;> simp
  rw [he]
  simp only [jointWeight,map_mul]
  ring

variable {c : Y → Z} {f : Y → ℝ}

theorem ignored_mean (h : Independent K c f) (W : X → Direction) :
    conditional (jointWeight p K) (c ∘ Prod.snd) (W ∘ Prod.fst) (fun z => C (f z.2)) =
    conditional (jointWeight p K) (c ∘ Prod.snd) (W ∘ Prod.fst)
      (fun z => C ((K z.1).mean f)) := by
  funext z
  rw [conditional,conditional]
  refine congrArg (· * (project univ (jointWeight p K) (c ∘ Prod.snd) (W ∘ Prod.fst) z)⁻¹) ?_
  rw [project_average,project_average _ (c ∘ Prod.snd) (fun t => (W ∘ Prod.fst) t *
    C ((K t.1).mean f))]
  refine congrArg (C (mass univ (jointWeight p K) (c ∘ Prod.snd) z)⁻¹ * ·) ?_
  rw [average,average,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  refine (sum_output p K c W x z f).trans (Eq.trans ?_
    (sum_output p K c W x z (fun _ => (K x).mean f)).symm)
  have he : (K x).mean (fun y => seen c z.2 y * (K x).mean f) =
      (K x).mean (seen c z.2) * (K x).mean f := by
    simp only [Law.mean,← mul_assoc,← sum_mul]
  rw [h x z.2,he]

theorem conditioned_test {W : X → Direction} (hW : ∀ x, constantCoeff (W x) = 1) (f : Y → ℝ) :
    conditional (jointWeight p K) Prod.snd (W ∘ Prod.fst) (fun z => C (f z.2)) =
      (fun z => C (f z.2)) := by
  funext z
  have h₀ := project_one (joint_positive p K) (W := W ∘ Prod.fst)
    (fun v => hW v.1) Prod.snd z
  rw [conditional,project_mul (b := Prod.snd) (V := fun y : X × Y => C (f y.2)) _ _
    (fun _ _ h => congrArg (fun t => C (f t)) h),mul_right_comm]
  rw [PowerSeries.mul_inv_cancel _ (by rw [h₀]; exact one_ne_zero),one_mul]

variable {V L : X × Y → Direction} {W : X → Direction}

theorem pass_output (h : Independent K c f) (hW : ∀ x, constantCoeff (W x) = 1)
    (hV : ∀ z, constantCoeff (V z) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w) (z : X × Y) :
    let q := jointWeight p K
    let a : X × Y → Z := c ∘ Prod.snd
    let H : X × Y → Direction := W ∘ Prod.fst
    let F := fun t : X × Y => C (f t.2)
    let G := fun t : X × Y => C ((K t.1).mean f)
    conditional q a V F z - conditional q a V (conditional q Prod.snd H G) z =
      error q Prod.snd a H V L F z - error q Prod.snd a H V L G z := by
  intro q a H F G
  have ho (t v : X × Y) (he : t.2 = v.2) : a t = a v := congrArg c he
  have hu : ∀ t, constantCoeff (H t) = 1 := fun t => hW t.1
  have hf := change_weight (joint_positive p K) (e := Prod.snd) ho hu hV hl F z
  have hg := change_weight (joint_positive p K) (e := Prod.snd) ho hu hV hl G z
  have he : conditional q Prod.snd H F = F := conditioned_test p K hW f
  have he' : conditional q a H F = conditional q a H G := ignored_mean p K h W
  rw [he,he'] at hf
  rw [hf,hg,add_sub_add_left_eq_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
