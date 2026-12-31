module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! Exchange the right variables of two samples agreeing on the
observed sites. On each such fiber the two remaining tests factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

variable {X Y : Type} {p f g : X → ℝ} {key : X → Y} {mix : X → X → X}

structure Exchange (key : X → Y) (p f g : X → ℝ) (mix : X → X → X) : Prop where
  twice : ∀ x y, mix (mix x y) (mix y x) = x
  same : ∀ x y, key x = key y → key (mix x y) = key x
  mass : ∀ x y, key x = key y → p (mix x y) * p (mix y x) = p x * p y
  left : ∀ x y, key x = key y → f (mix x y) = f x
  right : ∀ x y, key x = key y → g (mix x y) = g y

def average (p g : X → ℝ) (s : Finset X) :=
  (∑ x ∈ s, p x * g x) / ∑ x ∈ s, p x

theorem average_mem (hp : ∀ x, 0 ≤ p x) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (s : Finset X) :
    average p g s ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ := Finset.sum_nonneg (s := s) fun x _ => hp x
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hg x).1) h₀,?_⟩
  exact div_le_one_of_le₀ (Finset.sum_le_sum fun x _ =>
    mul_le_of_le_one_right (hp x) (hg x).2) h₀

variable [Fintype X]

def fiber (key : X → Y) (t : Y) := Finset.univ.filter (fun x => key x = t)

theorem Exchange.factor (h : Exchange key p f g mix) (t : Y) :
    (∑ x ∈ fiber key t, p x * (f x * g x)) * (∑ y ∈ fiber key t, p y) =
    (∑ x ∈ fiber key t, p x * f x) * ∑ y ∈ fiber key t, p y * g y := by
  let s := fiber key t
  have hs (x : X) : x ∈ s ↔ key x = t := by simp [s,fiber]
  let a (z : X × X) := (mix z.1 z.2,mix z.2 z.1)
  have ha (z : X × X) : a (a z) = z := Prod.ext (h.twice _ _) (h.twice _ _)
  have hm (z : X × X) (hz : z ∈ s ×ˢ s) : a z ∈ s ×ˢ s := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have e := (hs _).mp hx
    have e' := (hs _).mp hy
    exact mem_product.mpr ⟨(hs _).mpr ((h.same _ _ (e.trans e'.symm)).trans e),
      (hs _).mpr ((h.same _ _ (e'.trans e.symm)).trans e')⟩
  rw [sum_mul_sum,sum_mul_sum,← sum_product',← sum_product']
  refine sum_bij' (fun z _ => a z) (fun z _ => a z) hm hm (fun z _ => ha z) (fun z _ => ha z) ?_
  rintro ⟨x,y⟩ hxy
  have e := ((hs x).mp (mem_product.mp hxy).1).trans ((hs y).mp (mem_product.mp hxy).2).symm
  change p x * (f x * g x) * p y = p (mix x y) * f (mix x y) * (p (mix y x) * g (mix y x))
  rw [h.left _ _ e,h.right _ _ e.symm,mul_mul_mul_comm (p (mix x y)),h.mass _ _ e]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
