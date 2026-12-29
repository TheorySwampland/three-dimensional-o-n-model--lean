module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Cover
import Mathlib.Tactic.Ring

/-! Summing the deletion cost over the pieces of an edge strip, for all
rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {k g m : ℕ}
    {f : Observable} {A : ℝ}

private theorem accumulate (hm : 1 ≤ m) (hmg : 256 * m ≤ g)
    (h : ∀ D K : Finset LatticeBond, D ⊆ crossing (box (4 * k)) →
      K ⊆ crossing (box (4 * k)) → Disjoint D K → Patch k g m K →
        cut β ν (D ∪ K) f ≤ cut β ν D f + A)
    {S : Finset (Strip.Route × ℕ)} (hS : S ⊆ Strip.indices k g) :
    cut β ν (faces k m ∪ S.biUnion (Strip.group k g m)) f ≤
      partialMean β ν k m f + S.card * A := by
  induction S using Finset.induction_on with
  | empty => simp [cut, partialMean]
  | @insert b S hb ih =>
    let D := faces k m ∪ S.biUnion (Strip.group k g m)
    let L := Strip.group k g m b
    have hD : D ⊆ crossing (box (4 * k)) := by
      refine Finset.union_subset (faces_subset _ _) ?_
      intro e he
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
      exact Strip.group_subset _ _ _ a ha
    have hK : L \ D ⊆ crossing (box (4 * k)) :=
      Finset.sdiff_subset.trans (Strip.group_subset _ _ _ b)
    have hd : Disjoint D (L \ D) :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
    have hp : Patch k g m (L \ D) :=
      (Strip.group_patch hm hmg b (hS (Finset.mem_insert_self _ _))).subset Finset.sdiff_subset
    have he : faces k m ∪ (insert b S).biUnion (Strip.group k g m) = D ∪ (L \ D) := by
      rw [Finset.biUnion_insert, Finset.union_sdiff_self_eq_union,
        Finset.union_comm (Strip.group k g m b), ← Finset.union_assoc]
    rw [he, Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← add_assoc]
    exact (h D _ hD hK hd hp).trans
      (add_le_add_left (ih ((Finset.subset_insert _ _).trans hS)) _)

theorem PieceBound.edge {ζ C : ℝ} {J : ℕ} (h : PieceBound ζ C J)
    (hC : 0 < C) :
    EdgeBound ζ ((36 * 4097) * C) (max 256 J) := by
  filter_upwards [h] with r hr β ν hν f hf k hk hkr g m hg hm hmg
  have hm' : 1 ≤ m := by omega
  have hw : 256 * m ≤ g :=
    (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hmg
  have hJ : J * m ≤ g :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hmg
  have he := accumulate hm' hw (hr β ν hν f hf k hk hkr g m hg (by omega) hJ)
    (Finset.Subset.refl _)
  rw [Strip.cover hm' hw, cut_crossing hν hf (by omega : r ≤ 4 * k)] at he
  refine he.trans (add_le_add_right ?_ _)
  have hcount : ((Strip.indices k g).card : ℝ) ≤ (36 * 4097) * ((r : ℝ) / g) := by
    have hg' : 0 < g := by omega
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast Strip.count hkr (by omega : 256 ≤ g) (by omega)
  refine (mul_le_mul_of_nonneg_right hcount
    (mul_nonneg (by positivity) (average_nonneg hf _))).trans_eq ?_
  unfold edgeCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
