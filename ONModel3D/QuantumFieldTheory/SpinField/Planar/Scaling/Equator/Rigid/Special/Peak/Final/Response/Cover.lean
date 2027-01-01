module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Jensen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite disjoint partition with total relative height at most
one gives exponential control after any further local blanking. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)

variable {U : Finset Site} {X Y : Observable}

open StatisticalMechanics Finset

structure Mixture (F : Frame) (B : ℝ) (g : Point 2 → ℝ) : Prop where
  patches : ∃ (ι : Type) (s : Finset ι) (a : ι → ℝ) (p : ι → Set (Point 2)),
    (∀ i ∈ s, 0 < a i ∧ MeasurableSet (p i)) ∧ (∑ i ∈ s, a i) = 1 ∧
    (∀ y, g y ≠ 0 → ∃! i, i ∈ s ∧ y ∈ p i) ∧
    (∀ i ∈ s, ∀ y ∈ p i, g y ≤ a i * B) ∧
    (∀ i ∈ s, ∃ z, ∀ y ∈ p i, F.Covers y (move z (box ⌈1*exp F.t⌉₊)))

theorem Mixture.patch (h : Mixture F B g) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hg : PositiveSource g B) (hm : F.mass f ≤ M)
    (hl : 1 ≤ 1*exp F.t) (hn : P.n ≤ ⌈1*exp F.t⌉₊) :
    Patch F P f g M := by
  classical
  obtain ⟨ι,s,a,p,ha,h₁,hp,hb,hc⟩ := h.patches
  refine ⟨hρ,hf,hg,hm,?_⟩
  intro y k hy hk hkg D hd
  let v := fun i => (a i)⁻¹ • (p i).indicator k
  have hv (i) (hi : i ∈ s) : PositiveSource (v i) B := by
    obtain ⟨ht,hm⟩ := ha i hi
    refine ⟨⟨(hk.integrable.indicator hm).smul _,?_⟩,fun x => ?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact hk.compact
      intro x hx
      exact subset_tsupport k (show k x ≠ 0 from fun he => hx (by
        simp [v,Set.indicator,he]))
    change (a i)⁻¹ * (p i).indicator k x ∈ _
    by_cases he : x ∈ p i
    · rw [indicator_of_mem he]
      exact ⟨mul_nonneg (inv_pos.mpr ht).le (hk.nonneg x),
        (inv_mul_le_iff₀ ht).mpr ((hkg x).trans (hb i hi x he))⟩
    rw [indicator_of_notMem he,mul_zero]
    exact ⟨le_rfl,(hk.range x).1.trans (hk.range x).2⟩
  have he (i) (hi : i ∈ s) :
      Exponential D (F.site y) (F.field (v i)) (expense 1) P.C := by
    obtain ⟨z,hz⟩ := hc i hi
    refine P.field.window rfl hρ ⟨one_pos,le_rfl⟩ hl hn hy (hv i hi) (z := z) ?_ ?_
    · exact fun x hx => hz _ (by by_contra he; exact hx (by simp [v,he]))
    exact fun x hx => hd _ (by by_contra he; exact hx (by simp [v,Set.indicator,he]))
  refine convex_price s (fun i => F.field (v i)) (fun i hi => (ha i hi).1.le) h₁
    (Equator.Quiet.Profile.Insertion.expense_mem ⟨one_pos,le_rfl⟩) he
    (.of_continuous (Cloud.field_continuous hρ hk.toCompactSource)) ?_
  intro σ
  simp only [Frame.field,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i hi => (Source.Insertion.point_integrable hρ
    (hv i hi).integrable σ).const_mul (a i))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : k x = 0
  · simp [v,Set.indicator,hx]
  obtain ⟨i,⟨hi,hix⟩,hu⟩ := hp x (ne_of_gt
    ((lt_of_le_of_ne (hk.nonneg x) (Ne.symm hx)).trans_le (hkg x)))
  dsimp only
  rw [sum_eq_single_of_mem i hi]
  · simp only [v,Pi.smul_apply,smul_eq_mul,indicator_of_mem hix]
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (ha i hi).1.ne',one_mul]
  intro j hj hji
  have hnot : x ∉ p j := fun h' => hji (hu _ ⟨hj,h'⟩)
  simp [v,hnot]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
