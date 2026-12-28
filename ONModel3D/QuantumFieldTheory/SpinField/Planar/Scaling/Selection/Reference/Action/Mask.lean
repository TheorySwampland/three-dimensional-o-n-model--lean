module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.Pull

/-! Ordinary indicator masks lift to formal cylinder events and commute with channel testing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open MvPowerSeries Letter.Reverse
open Meet.Reading (project)
open scoped Classical

variable {ι A : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Finite word indicators acting on the ordinary real test space. -/
structure Mask (A : Type) [Fintype A] (E : Type*) [AddCommGroup E] [Module ℝ E] where
  mark : ∀ S : Finset Site, (↥S → A) → Module.End ℝ E
  total : ∀ S e, ∑ x, mark S x e = e
  nested : ∀ {S T : Finset Site} (h : S ⊆ T) x y e,
    mark S x (mark T y e) = if project h y = x then mark T y e else 0

namespace Mask

variable (m : Mask A E)

def events (ι : Type) [DecidableEq ι] : Events A ι (Series ι E) where
  mark S x := Series.linear (m.mark S x)
  total S w := by
    apply Series.ext
    intro d
    rw [map_sum]
    exact m.total _ _
  nested h x y w := by
    apply Series.ext
    intro d
    rw [Series.term_linear,Series.term_linear,m.nested h]
    split
    · rfl
    exact (map_zero _).symm

omit [Fintype ι] in
theorem embed (S : Finset Site) (x : ↥S → A) (e : E) :
    (m.events ι).mark S x (Series.embed e) = Series.embed (m.mark S x e) :=
  Series.linear_embed _ _

variable {c : ℕ}

def pull (K : Channel c A) (S : Finset Site) (x : ↥S → A) : Module.End ℝ E :=
  ∑ y, (K.block S y).mass x • m.mark (K.support S) y

omit [Fintype ι] in
theorem pull_embed (K : Channel c A) (S : Finset Site) (x : ↥S → A) (e : E) :
    (m.events ι).pull K S x (Series.embed e) = Series.embed (m.pull K S x e) := by
  apply Series.ext
  intro d
  simp only [Events.pull_apply,map_sum,m.embed,Series.term_C,Series.term_embed,pull,
    LinearMap.sum_apply,LinearMap.smul_apply]
  by_cases hd : d = 0 <;> simp [hd]

end Mask

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
