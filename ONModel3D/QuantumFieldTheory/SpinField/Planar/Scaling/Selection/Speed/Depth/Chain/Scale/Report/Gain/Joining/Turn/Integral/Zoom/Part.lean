module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Touch

/-! Both ordered subfamilies at an opening gate are compatible with dilation, including split chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Slot (shrinkBy)
open Room (tag Proper)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {a b : Spacing} {n m : ℕ} {A B K : ℝ}

theorem low (a : Spacing) (q : Flow.Sphere) (i : Item) :
    (ball a q,i.scale a) ∈ lowSet ↔ (q,i) ∈ lowSet := by
  simp only [lowSet,Set.mem_ofPred_eq,center,length,Item.center_scale,Item.first_scale,
    ← smul_sub,Stress.Geometry.radius_smul a.property.le,← mul_add,mul_lt_mul_iff_right₀ a.property]

theorem high (a : Spacing) (B : ℝ) (q : Flow.Sphere) (i : Item) :
    (ball a q,i.scale a) ∈ highSet B ↔ (q,i) ∈ highSet B := by
  simp only [highSet,Set.mem_ofPred_eq,center,length,Item.center_scale,Item.last_scale,
    ← smul_sub,Stress.Geometry.radius_smul a.property.le,← mul_add,mul_lt_mul_iff_right₀ a.property]

theorem below (a : Spacing) (B r R : ℝ) (n : ℕ) :
    Flow.below B (a.val*r) (a.val*R) n = Flow.below B r R n := by
  simp only [Flow.below,mul_assoc,mul_lt_mul_iff_right₀ a.property]

theorem within (a : Spacing) (B r R : ℝ) (n : ℕ) :
    Flow.within B (a.val*r) (a.val*R) n = Flow.within B r R n := by
  simp only [Flow.within,mul_assoc,mul_le_mul_iff_right₀ a.property]

theorem lowItem (a : Spacing) (B : ℝ) (q : Flow.Sphere) (i : Item) :
    Flow.lowItem B (ball a q) (i.scale a) = (Flow.lowItem B q i).scale a := by
  rcases i with i|⟨x,p,n⟩
  · rfl
  have he : a.val • x = (ball a q).1 ↔ x = q.1 :=
    (smul_right_injective _ a.property.ne').eq_iff
  simp only [Flow.lowItem,Item.scale,Sum.map_inr,he,length,below]
  split <;> rfl

theorem highItem (a : Spacing) (B : ℝ) (hB : 0 < B) (q : Flow.Sphere) (i : Item) :
    Flow.highItem B hB (ball a q) (i.scale a) = (Flow.highItem B hB q i).scale a := by
  rcases i with i|⟨x,p,n⟩
  · rfl
  have he : a.val • x = (ball a q).1 ↔ x = q.1 :=
    (smul_right_injective _ a.property.ne').eq_iff
  simp only [Flow.highItem,Item.scale,Sum.map_inr,he,length,within,mul_assoc]
  split <;> rfl

theorem inner (a : Spacing) (B : ℝ) (q : Flow.Sphere) (w : Flow.Family) :
    innerPart B (ball a q) (shrinkBy a w) = shrinkBy a (innerPart B q w) := by
  rw [innerPart,innerPart,sift a lowSet q w (low a q)]
  exact each (lowItem a B q) _

theorem outer (a : Spacing) (B : ℝ) (hB : 0 < B) (q : Flow.Sphere) (w : Flow.Family) :
    outerPart B hB (ball a q) (shrinkBy a w) = shrinkBy a (outerPart B hB q w) := by
  rw [outerPart,outerPart,sift a _ q w (high a B q)]
  exact each (highItem a B hB q) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
