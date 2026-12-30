module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection

/-! An injective record change with one stored cell controls a
conditional reading. Its cost depends on one alphabet and is uniform
in the size of the full record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

open Draw (Tape Task Cell)
open Trial (Joint)
open Trace (conditional)
variable {Ω E C : Type} {s p l : ℕ} [Fintype Ω] [Fintype Θ] [Fintype C] [Nonempty C]
    {W : Tape Ω Θ A B C E s m R} {J : Joint Ω Θ A B R' R} {c : ℝ}

theorem fiber_price {f : Ω → U} {g : Ω → E} (x : Ω)
    (Q : Law Ω) (u : Ω → C × Ω) (hu : Function.Injective u)
    (hf : ∀ y, f y = f x → f (u y).2 = f x ∧ g (u y).2 = g x)
    (hq : ∀ y, c * Q.mass y ≤ Q.mass (u y).2) :
    c / Fintype.card C ≤ Trace.conditional univ Q.mass f g (f x) (g x) := by
  let T := univ.filter (fun y => Trace.joint f g y = (f x,g x))
  let S := univ.filter (fun y => f y = f x)
  have hz : 0 < ∑ y ∈ S, Q.mass y :=
    sum_pos (fun y _ => Q.positive y) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hc : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have he : S.image u ⊆ (univ : Finset C) ×ˢ T := by
    intro z h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := hf y (mem_filter.mp hy).2
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,Prod.ext ha hb⟩⟩
  have heq : Trace.mass univ Q.mass (Trace.joint f g) (f x,g x) = ∑ z ∈ T, Q.mass z := by
    unfold Trace.mass T
    exact sum_congr (Meet.Reading.same_filter fun _ => Iff.rfl) (fun _ _ => rfl)
  apply (div_le_div_iff₀ hc hz).mpr
  rw [heq]
  calc
    _ = ∑ y ∈ S, c * Q.mass y := mul_sum ..
    _ ≤ ∑ y ∈ S, Q.mass (u y).2 := sum_le_sum fun y _ => hq y
    _ = ∑ z ∈ S.image u, Q.mass z.2 :=
      (sum_image (s := S) (f := fun z : C × Ω => Q.mass z.2) hu.injOn).symm
    _ ≤ ∑ z ∈ (univ : Finset C) ×ˢ T, Q.mass z.2 :=
      sum_le_sum_of_subset_of_nonneg he (fun z _ _ => (Q.positive z.2).le)
    _ = (∑ z ∈ T, Q.mass z) * (Fintype.card C:ℝ) := by
      rw [sum_product]
      change (∑ _ : C, ∑ z ∈ T, Q.mass z) = _
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
