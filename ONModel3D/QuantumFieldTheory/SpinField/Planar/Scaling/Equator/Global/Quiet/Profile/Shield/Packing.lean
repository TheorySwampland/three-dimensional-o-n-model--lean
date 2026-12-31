module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Paid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Base
import Mathlib.Tactic.Positivity

/-! Two paid readings inside one screen may be combined at a
uniform cost. The larger region reserves a full free annulus,
so the two inner reference graphs can be chosen after the
enclosing graph has been specified. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics Filter Stress.Fixed
open Price (Paid)

structure Packing (C : ℝ) (N : ℕ) : Prop where
  pos : 0 < C
  mul : ∀ {I J : Finset Site} {a : Site → ℝ} {R : ℕ} {M L : ℝ} {X Y : Observable},
    N ≤ R → 0 ≤ a → I ⊆ box R → Disjoint J (box (512*R)) →
    Paid I a X M → Paid J a Y L → Paid (box (8192*R) ∪ J) a (X*Y) (C*M*L)

theorem packing (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    ∃ C : ℝ, ∃ N : ℕ, Packing C N := by
  obtain ⟨k,hk,h⟩ := zero_field ν
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hk' := zero_lt_one.trans hk
  refine ⟨k*k,max 8 N,by positivity,?_⟩
  intro I J a R M L X Y hR ha hi hj hp hq
  constructor
  intro Ω D hd hΩ
  have h₀ : box (8192*R) ⊆ D := Finset.subset_union_left.trans hd
  have h₁ : J ⊆ D := Finset.subset_union_right.trans hd
  have h₂ : I ⊆ D := hi.trans ((Critical.Cut.box_subset (by omega)).trans h₀)
  have h₃ : I ⊆ D ∩ box R := fun _ h => Finset.mem_inter.mpr ⟨h₂ h,hi h⟩
  have h₄ : J ⊆ D \ box (512*R-1) := fun _ h => Finset.mem_sdiff.mpr
    ⟨h₁ h,fun he => Finset.disjoint_left.mp hj h (Critical.Cut.box_subset (by omega) he)⟩
  have h₅ : I ⊆ box (8192*R) ∪ J := hi.trans ((Critical.Cut.box_subset
    (by omega : R ≤ 8192*R)).trans Finset.subset_union_left)
  have h₆ : J ⊆ box (8192*R) ∪ J := Finset.subset_union_right
  have h₇ : Disjoint I J := Disjoint.mono_left
    (hi.trans (Critical.Cut.box_subset (by omega))) hj.symm
  have hs : Stack D a k R 0 := by
    intro d ht hu
    rw [show radius R 0 = R by simp [radius]] at hu
    refine (hN d (by omega)).annulus (by omega)
      (Finset.sdiff_subset.trans ((Critical.Cut.box_subset (by omega)).trans h₀)) ha ?_
    intro z _
    rw [zero_div]
    exact ha z
  have hs₀ : I ⊆ D ∩ box (8*R) := h₃.trans (Finset.inter_subset_inter
    (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega)))
  have hs₁ : J ⊆ D \ box (8*R) := h₄.trans (Finset.sdiff_subset_sdiff
    (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega)))
  obtain ⟨P,hP,sp,hp₀,hp₁⟩ := (hp.charge hs₀ (Finset.inter_subset_left.trans hΩ)).representative
  obtain ⟨Q,hQ,sq,hq₀,hq₁⟩ := (hq.charge hs₁ (Finset.sdiff_subset.trans hΩ)).representative
  refine ⟨hp.bounded.mul hq.bounded,fun _ _ e => congrArg₂ (· * ·)
    (hp.support.mono (Finset.coe_subset.mpr h₅) e)
    (hq.support.mono (Finset.coe_subset.mpr h₆) e),P*Q,hP.mul hQ,
    fun _ _ e => congrArg₂ (· * ·) (sp.mono (Finset.coe_subset.mpr h₅) e)
      (sq.mono (Finset.coe_subset.mpr h₆) e),?_,?_⟩
  · let o : ↥D := ⟨0,h₀ (Construction.Displacement.origin_mem _)⟩
    have he := hs.absolute o (by omega) ha hk hP (sp.mono (Finset.coe_subset.mpr h₃))
      hQ (sq.mono (Finset.coe_subset.mpr h₄))
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp₀ (mul_self_nonneg _)) hq₀
      (abs_nonneg_mean ..) (mul_nonneg (mul_self_nonneg _) hp.nonneg))
  intro W hW sw
  have he : J ⊆ Ω \ I := fun _ h => Finset.mem_sdiff.mpr
    ⟨hΩ (h₁ h),Finset.disjoint_left.mp h₇.symm h⟩
  have he' : I ⊆ Ω \ J := fun _ h => Finset.mem_sdiff.mpr
    ⟨hΩ (h₂ h),Finset.disjoint_left.mp h₇ h⟩
  have sy : DependsOn (Y*W) (↑(Ω \ I) : Set Site) := fun _ _ e =>
    congrArg₂ (· * ·) (hq.support.mono (Finset.coe_subset.mpr he) e)
      (sw.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h₅)) e)
  have sx : DependsOn (P*W) (↑(Ω \ J) : Set Site) := fun _ _ e =>
    congrArg₂ (· * ·) (sp.mono (Finset.coe_subset.mpr he') e)
      (sw.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h₆)) e)
  rw [mul_assoc,hp₁ (Y*W) (hq.bounded.mul hW) sy,mul_left_comm P Y W,
    hq₁ (P*W) (hP.mul hW) sx,mul_left_comm Q P W,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
