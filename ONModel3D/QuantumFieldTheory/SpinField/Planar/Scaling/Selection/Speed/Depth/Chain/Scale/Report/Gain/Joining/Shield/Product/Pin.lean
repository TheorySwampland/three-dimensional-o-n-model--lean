module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Taylor
public import UniqueCFT.Lattice.Report.Local

/-! Fix only the activated letters. The probability paid for restoring
their values is a power of the private floor indexed by this set
alone. All other letters stay under the original conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law splice)

namespace Letter

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    {κ : ℝ} {g : (I → A) → ℝ}

def pinned (J : Finset I) (a w : I → A) : ℝ :=
  if ∀ i ∈ J, w i = a i then 1 else 0

theorem pin_mass (K : I → Law A) (J : Finset I) (a : I → A) :
    (Law.array K).mean (pinned J a) = ∏ i ∈ J, (K i).mass (a i) := by
  let f (i : I) (y : A) : ℝ := if i ∈ J → y = a i then 1 else 0
  have he : pinned J a = fun w => ∏ i, f i (w i) := by
    funext w
    simp only [pinned,f,Fintype.prod_boole]
  rw [he,Law.array_factor]
  have hx (i : I) : (K i).mean (f i) = if i ∈ J then (K i).mass (a i) else 1 := by
    by_cases hi : i ∈ J
    · simp [f,hi,Law.mean]
    simp [f,hi]
  simp_rw [hx]
  rw [← prod_filter]
  simp

theorem pin_cost (K : I → Law A) (J : Finset I) (a : I → A)
    (hκ : 0 < κ) (hk : ∀ i y, κ ≤ (K i).mass y) (hg : ∀ w, 0 ≤ g w) :
    κ^J.card * (Law.array K).mean (fun w => g (splice J a w)) ≤ (Law.array K).mean g := by
  let u := fun w => g (splice J a w)
  have hp : UniqueCFT.Report.Reads J (pinned J a) := by
    intro w z he
    have hh : (∀ i ∈ J, w i = a i) ↔ (∀ i ∈ J, z i = a i) :=
      ⟨fun h i hi => (he i hi).symm.trans (h _ hi),fun h i hi => (he i hi).trans (h _ hi)⟩
    simp only [pinned,hh]
  have hu : UniqueCFT.Report.Reads Jᶜ u := by
    intro w z he
    refine congrArg g (funext fun i => ?_)
    by_cases hi : i ∈ J
    · simp only [splice,ite_eq_left hi]
    simp only [splice,ite_eq_right hi,he i (mem_compl.mpr hi)]
  have hl : κ^J.card ≤ (Law.array K).mean (pinned J a) := by
    rw [pin_mass,← prod_const]
    exact prod_le_prod₀ (fun _ _ => hκ.le) (fun _ _ => hk _ _)
  refine (mul_le_mul_of_nonneg_right hl ((Law.array K).mean_nonneg
    (f := u) (fun _ => hg _))).trans ?_
  rw [← Law.array_disjoint hp hu disjoint_compl_right]
  refine Law.mean_mono _ fun w => ?_
  by_cases hw : ∀ i ∈ J, w i = a i
  · have he : splice J a w = w := by
      funext i
      by_cases hi : i ∈ J
      · exact (ite_eq_left hi).trans (hw i hi).symm
      exact ite_eq_right hi
    simp only [pinned,ite_eq_left hw,one_mul,u,he,le_refl]
  rw [pinned,ite_eq_right hw,zero_mul]
  exact hg _

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
