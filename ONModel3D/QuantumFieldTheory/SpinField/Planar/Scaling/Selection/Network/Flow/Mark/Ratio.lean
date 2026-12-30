module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Residue
import Mathlib.Algebra.Group.Commute.Units

/-! For commensurable ratios, dilate both endpoints to put the inner scale on the original lattice. The center leg accounts for the residue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Letter.Period.Magnetic
open Short (lens lens_val)
open Slot (shrinkBy)

variable {J : Type} [CommRing J] [Algebra ℝ J] {H : Family → J}
    {B b : Spacing} {h k : J} {γ δ : ℝ} {p q : ℕ}

/-- Common dilation of a word and change of the unit of a central leg. -/
structure Dilates (H : Family → J) (B : Spacing) (h : J) : Prop where
  common : ∀ n w, Plain w → H (shrinkBy (lens B n) w) = H w
  center : ∀ n O, Exterior O → ∀ i, H (join O (shrinkBy (lens B n) (leaf (Frame.unit,i)))) =
    h^n * H (join O (leaf (Frame.unit,i)))

omit [Algebra ℝ J] in
theorem Dilates.shift (a : Dilates H B h) {O I : Family} (ho : Plain O) (hi : Plain I)
    (j : ℕ) : H (join O (shrinkBy (lens B j) I)) =
      H (join (shrinkBy (dial B j) O) I) := by
  have he := a.common j _ ((plain_scale (dial B j) ho).join hi)
  rwa [scale_join,scale_restore] at he

omit [Algebra ℝ J] in
theorem Dilates.read (a : Dilates H B h) {O : Family} (ho : Exterior O) (j : ℕ)
    (c : Fin 2 → J) :
    (∑ i, c i * H (join (shrinkBy (dial B j) O) (leaf (Frame.unit,i)))) =
      h^j * ∑ i, c i * H (join O (leaf (Frame.unit,i))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Plain (leaf (Frame.unit,i)) := fun _ => rfl
  rw [← a.shift ho.1 hi j,a.center j O ho,mul_left_comm]

theorem ratio (a : Dilates H B h) (t : Short.Leading H b δ k)
    (hp : 0 < p) (hb : B.val^p = b.val^q) (hg : γ^p = δ^q) (hk : h^p = k^q) :
    Short.Leading H B γ h := by
  refine ⟨(isUnit_pow_iff hp.ne').mp (hk.symm ▸ t.unit.pow q),?_⟩
  intro I hi hs hn
  obtain ⟨c,hc⟩ := t.odd I hi hs hn
  refine ⟨c,fun O ho h₁ h₂ => ?_⟩
  have he : Exterior O := ⟨ho,h₁,h₂⟩
  apply residue_bound hp hg hk
  intro j
  let U := shrinkBy (dial B j) O
  have hu : Exterior U := he.scale _
  refine ⟨fun n => H (join U (shrinkBy (lens b n) I)),?_,fun n => ?_⟩
  · rw [← a.read he]
    exact hc U hu.1 hu.2.1 hu.2.2
  rw [scale_period hb,a.shift ho (plain_scale _ hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
