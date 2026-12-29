module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum
import Mathlib.Tactic.Linarith

/-! The free-state bound for increasing the angular resolution while
keeping a label at its original precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Digit

open Filter MeasureTheory UniqueCFT.Entropy StatisticalMechanics
open Plane (block Bit)
open Plane.Bridge (Config)
open Plane.Tail (quota)
open Entry (head Head observe)
open Recovery.Block.Variation (cell)
open NonGaussian (betaChi)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {A P : Finset Sweep.Site} {k m : ℕ} {D : Finset Bit} {ν : ProbabilityMeasure Config}

private def registers (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D) :
    Pattern D ≃ Head A P k × extra A P k m × Pattern (D \ block m P) :=
  (regionCoordinates (Plane.block_mono (le_refl k) ha)
    ((Plane.block_mono h (Finset.Subset.refl P)).trans hp)).trans
      ((Equiv.refl _).prodCongr (exterior ha h hp))

private theorem registers_agree (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D)
    (x : Head A P k) (y : Pattern (D \ block m P)) (u w : extra A P k m)
    (i : D) (hi : i.val ∉ high P k m) :
    (registers ha h hp).symm (x,u,y) i = (registers ha h hp).symm (x,w,y) i := by
  by_cases he : i.val ∈ block k P
  · simp [-Plane.mem_block,registers,regionCoordinates,Mutual.subsetSplit,split,he]
  · have hf : i.val ∉ block m P := fun hf => hi (Finset.mem_sdiff.mpr ⟨hf,he⟩)
    simp [-Plane.mem_block,registers,regionCoordinates,exterior,Mutual.subsetSplit,split,high,he,hf]

private theorem law_registers (ν : ProbabilityMeasure Config)
    (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D)
    (x : Head A P k) (y : Pattern (D \ block m P)) (u : extra A P k m) :
    law ν A P k m D ((x,u),y) =
      (Plane.data ν).toMeasure.real (cylinder ((registers ha h hp).symm (x,u,y))) := by
  let e := registers ha h hp
  have he (σ : Config) : e (observe D σ) =
      (head A P k σ,tail A P k m σ,observe (D \ block m P) σ) := rfl
  rw [law,Plane.data,ProbabilityMeasure.toMeasure_map,measureReal_def,measureReal_def,
    Measure.map_apply Plane.measurable_word (measurableSet_cylinder _)]
  congr 2
  ext σ
  change ((head A P k σ,tail A P k m σ) = (x,u) ∧ observe (D \ block m P) σ = y) ↔
    observe D σ = e.symm (x,u,y)
  rw [← e.injective.eq_iff,he,e.apply_symm_apply]
  simp only [Prod.mk.injEq,and_assoc]

theorem law_ratio (hν : IsFreeBoundaryState betaChi ν)
    (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D)
    (x : Head A P k) (y : Pattern (D \ block m P)) (u w : extra A P k m) :
    law ν A P k m D ((x,u),y) ≤ Real.exp (quota betaChi P k) * law ν A P k m D ((x,w),y) := by
  rw [law_registers ν ha h hp,law_registers ν ha h hp]
  let d (i : Bit) := Plane.Weight.price betaChi i.2
  have hD : high P k m ⊆ D := Finset.sdiff_subset.trans hp
  refine (Channel.Tail.pattern_ratio hD d (fun _ _ => Plane.Weight.price_nonneg _ _)
    (fun i _ => Plane.Weight.free_pair hν i) _ _ (registers_agree ha h hp x y u w)).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg
  have hs := Plane.Tail.remainder betaChi P h
  rw [← Finset.mul_sum] at hs
  change 4 * (∑ i ∈ high P k m, d i) ≤ _ at hs
  linarith only [hs,Plane.Tail.quota_nonneg betaChi P k]

def cost (P : Finset Sweep.Site) (k : ℕ) := 8 * (Real.exp (quota betaChi P k) - 1)

theorem cost_small (P : Finset Sweep.Site) : Tendsto (cost P) atTop (𝓝 0) := by
  unfold cost
  simpa only [Real.exp_zero,sub_self,mul_zero] using
    (((Plane.Tail.small betaChi P).rexp.sub_const 1).const_mul 8)

theorem left_refine {I : Type} [DecidableEq I] (hν : IsFreeBoundaryState betaChi ν)
    (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D) (a : Head A P k → I) :
    Entry.left ν.toMeasure (head A P k) (observe (D \ block k P)) (Label.tag a) ≤
      Entry.left ν.toMeasure (head A P m) (observe (D \ block m P)) (Label.tag (lift h a)) +
        cost P k := by
  let p := law ν A P k m D
  rw [left_low _ ha h hp,left_lift _ h,
    Entry.left_joint _ ((measurable_tail A P k m).prodMk (Entry.measurable_observe _)) _
      (p := fun z => p ((z.1,z.2.1),z.2.2)) (law_low ν A P k m D),
    Entry.left_joint _ (Entry.measurable_observe _) _ (p := p) (fun _ _ => rfl)]
  exact move_high (Label.tag a) (fun _ => measureReal_nonneg) (sum_law ν A P k m D)
    (Real.one_le_exp (Plane.Tail.quota_nonneg betaChi P k)) (law_ratio hν ha h hp)

end Digit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
