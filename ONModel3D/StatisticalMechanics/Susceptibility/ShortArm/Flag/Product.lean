module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Split
import Mathlib.Tactic

/-! Conditional independence for two disjoint families of bonds in a
larger sample. Other edges, including crossing edges, are integrated
out. The first family remains an explicit sum over exterior records. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

variable {B C E : Finset Bond}

theorem draw_restrict_sum (hB : B ⊆ E) (β : ℝ) (t : Site → ℝ) (G : Finset Bond → ℝ) :
    draw β E t (fun A => G (A ∩ B)) = ∑ D ∈ B.powerset, G D * weight β B t D := by
  rw [draw_restrict hB,draw]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem draw_split_product (hB : B ⊆ E) (hC : C ⊆ E) (hd : Disjoint B C)
    (β : ℝ) (t : Site → ℝ) (G F : Finset Bond → ℝ) :
    draw β E t (fun A => G (A ∩ B) * F (A ∩ C)) =
      ∑ D ∈ B.powerset, G D * (weight β B t D * draw β C t F) := by
  have hc : C ⊆ E \ B := fun _ h =>
    Finset.mem_sdiff.mpr ⟨hC h,fun h' => Finset.disjoint_left.mp hd h' h⟩
  rw [draw_split hB,draw]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [mul_left_comm (G D), ← draw_restrict hc, ← draw_mul β _ _ (G D)]
  refine congrArg (weight β B t D * ·) (draw_congr fun A hA => ?_)
  have h₁ : Disjoint D C := hd.mono_left (Finset.mem_powerset.mp hD)
  have h₂ : Disjoint A B := Finset.sdiff_disjoint.mono_left hA
  rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hD),
    Finset.disjoint_iff_inter_eq_empty.mp h₂,Finset.union_empty,
    Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp h₁,Finset.empty_union]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
