module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Increase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Lower.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Monotonicity bounds the free increment from above and lets disjoint gains be added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure

open Length (Band)
open StatisticalMechanics
open Planar.Recovery.Plane.Pressure (increase tip)

section Local

open Filter MeasureTheory PhaseDiagram
open LayerBridge.Twist (graphWeight continuous_graphWeight)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_subset)
open Planar.Recovery.Plane.Pressure (place chart slot support retained patch center
  tip_slot chart_injective)

variable (β : Band) {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
open Planar.Recovery.Plane.Pressure (restrict_integral patch_support)
open Critical (mem_box_norm)

omit [Fintype T] in
/-- Filling the patch leaves all exterior couplings unchanged. -/
theorem outer_eq (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r) :
    outerBond β p c (box (4*r)) (A ∪ patch p c r) =
      outerBond β p c (box (4*r)) A := by
  funext e
  by_cases hs : e ∈ support p c (box (4*r))
  · simp only [outerBond,ite_eq_left hs]
  have he : e.1 ∉ patch p c r := fun hm => hs (patch_support p c r hr hm)
  simp only [outerBond,ite_eq_right hs,bond,Finset.mem_union,he,or_false]

/-- The pressure contribution of the chart's inner couplings is its free
lattice partition function. -/
theorem inner_total {p : Site →+ T} {Ω : Finset Site} (c : T) (o : ↥Ω)
    (hp : Set.InjOn p (Ω : Set Site)) (A : Finset T) :
    (∫ z, graphWeight Prod.fst (tip p) (innerBond β p c Ω A) z ∂XY.product T) =
      total β o (retained p c Ω A) := by
  calc
    _ = ∫ z, Tube.weight (β : ℝ) o (retained p c Ω A) (z ∘ chart p c Ω) ∂XY.product T :=
      integral_congr_ae (Eventually.of_forall (inner_weight β c o hp A))
    _ = _ := restrict_integral (chart_injective c hp) (continuous_graphWeight _ _ _)

omit [Fintype T] in
private theorem inner_add (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r) :
    innerBond β p c (box (4*r)) A + (bond β (A ∪ patch p c r) - bond β A) =
      innerBond β p c (box (4*r)) (A ∪ patch p c r) := by
  funext e
  simp only [Pi.add_apply,Pi.sub_apply]
  by_cases hs : e ∈ support p c (box (4*r))
  · simp only [innerBond,ite_eq_left hs]
    ring
  have he : bond β (A ∪ patch p c r) e = bond β A e := by
    simpa only [outerBond,ite_eq_right hs] using congrFun (outer_eq β p c r A hr) e
  simp only [innerBond,ite_eq_right hs,he,sub_self,add_zero]

/-- Filling the patch increases the periodic pressure by at least the free
pressure increment in its encompassing chart. -/
theorem lower (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r)
    (h : Set.InjOn p (↑(box (5*r)) : Set Site)) :
    change β p c r A ≤ value β p (A ∪ patch p c r) - value β p A := by
  let Ω := box (4*r)
  let B := A ∪ patch p c r
  let J := bond β A
  let L := innerBond β p c Ω A
  let M := bond β B - J
  have hp : Set.InjOn p (Ω : Set Site) := h.mono (by
    intro x hx
    exact mem_box_norm.mpr ((mem_box_norm.mp hx).trans
      (by exact_mod_cast (Nat.mul_le_mul_right r (by decide : 4 ≤ 5)))))
  have hzero (D : Finset T) (e : T × Fin 3) : 0 ≤ bond β D e :=
    ite_nonneg (Length.in_band β.property).1.le le_rfl
  have hL : 0 ≤ L := fun e => ite_nonneg (hzero A e) le_rfl
  have hM : 0 ≤ M := by
    intro e
    change 0 ≤ bond β B e - bond β A e
    apply sub_nonneg.mpr
    by_cases he : e.1 ∈ A
    · have hh : e.1 ∈ B := Finset.mem_union_left _ he
      simp only [bond,ite_eq_left he,ite_eq_left hh,le_refl]
    simpa only [bond,ite_eq_right he] using hzero B e
  have hJ : L ≤ J := by
    intro e
    change innerBond β p c Ω A e ≤ bond β A e
    unfold innerBond
    split
    · exact le_rfl
    · exact hzero A e
  have hLadd : L + M = innerBond β p c Ω B := inner_add β p c r A hr
  have hJadd : J + M = bond β B := by
    funext e
    change J e + (bond β B e - J e) = bond β B e
    ring
  have hi := increase Prod.fst (tip p) hL hM hJ
  rw [hLadd,hJadd,inner_total β c (center r) hp B,inner_total β c (center r) hp A] at hi
  change total β (center r) (retained p c Ω B) * partition β p A ≤
    partition β p B * total β (center r) (retained p c Ω A) at hi
  have hB := total_pos β (center r) (retained p c Ω B)
  have hA := total_pos β (center r) (retained p c Ω A)
  have hl := Real.log_le_log (mul_pos hB (partition_pos β p A)) hi
  rw [Real.log_mul hB.ne' (partition_pos β p A).ne',Real.log_mul (partition_pos β p B).ne' hA.ne'] at hl
  unfold change price value
  change Real.log (total β (center r) (retained p c Ω B)) -
      Real.log (total β (center r) (retained p c Ω A)) ≤
    Real.log (partition β p B) - Real.log (partition β p A)
  linarith only [hl]

end Local

section

open Finset

variable (β : Band)

variable {T : Type} [DecidableEq T]

private theorem bond_nonneg (A : Finset T) : 0 ≤ bond β A := by
  intro e
  unfold bond
  split
  · exact (Length.in_band β.property).1.le
  · exact le_rfl

private theorem bond_mono {A B : Finset T} (hAB : A ⊆ B) : bond β A ≤ bond β B := by
  intro e
  by_cases ha : e.1 ∈ A
  · simp only [bond,ite_eq_left ha,ite_eq_left (hAB ha),le_refl]
  · have h := bond_nonneg β B e
    simpa only [bond,ite_eq_right ha,Pi.zero_apply] using h

private theorem bond_union {A B : Finset T} (hd : Disjoint A B) :
    bond β (A ∪ B) = bond β A + bond β B := by
  funext e
  by_cases ha : e.1 ∈ A
  · have hb : e.1 ∉ B := fun h => disjoint_left.mp hd ha h
    simp only [bond,Pi.add_apply,ite_eq_right hb,mem_union,ha,true_or,ite_true,add_zero]
  · by_cases hb : e.1 ∈ B
    · simp only [bond,Pi.add_apply,ite_eq_right ha,mem_union,hb,or_true,ite_true,zero_add]
    · simp only [bond,Pi.add_apply,mem_union,ha,hb,or_self,ite_false,add_zero]

variable [AddCommGroup T] [Fintype T]

private theorem gain_mono (p : Site →+ T) (A B P : Finset T) (hd : Disjoint B P) :
    value β p (A ∪ P) - value β p A ≤ value β p ((A ∪ B) ∪ P) - value β p (A ∪ B) := by
  let D := P \ A
  have hAD : Disjoint A D := disjoint_sdiff
  have hABD : Disjoint (A ∪ B) D :=
    disjoint_union_left.mpr ⟨hAD,hd.mono_right sdiff_subset⟩
  have hUnion {U : Finset T} (hAU : A ⊆ U) : U ∪ D = U ∪ P := by
    ext x
    by_cases hx : x ∈ A
    · have hu := hAU hx
      simp only [mem_union,hu,true_or]
    · simp only [D,mem_sdiff,mem_union,hx,not_false_eq_true,and_true]
  have h := increase Prod.fst (tip p) (bond_nonneg β A) (bond_nonneg β D)
    (bond_mono β (show A ⊆ A ∪ B from subset_union_left))
  rw [← bond_union β hAD, ← bond_union β hABD] at h
  change partition β p (A ∪ D) * partition β p (A ∪ B) ≤
    partition β p ((A ∪ B) ∪ D) * partition β p A at h
  rw [hUnion Subset.rfl,hUnion subset_union_left] at h
  have hl := Real.log_le_log
    (mul_pos (partition_pos β p (A ∪ P)) (partition_pos β p (A ∪ B))) h
  rw [Real.log_mul (partition_pos β p (A ∪ P)).ne' (partition_pos β p (A ∪ B)).ne',
    Real.log_mul (partition_pos β p ((A ∪ B) ∪ P)).ne' (partition_pos β p A).ne'] at hl
  unfold value
  linarith only [hl]

theorem gain_sum (p : Site →+ T) (A : Finset T) {ι : Type} (s : Finset ι)
    (P : ι → Finset T) (hd : (s : Set ι).PairwiseDisjoint P) :
    (∑ i ∈ s, (value β p (A ∪ P i) - value β p A)) ≤
      value β p (A ∪ s.biUnion P) - value β p A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : (s : Set ι).PairwiseDisjoint P :=
      fun _ hx _ hy hxy => hd (mem_insert_of_mem hx) (mem_insert_of_mem hy) hxy
    have hd' : Disjoint (s.biUnion P) (P i) := by
      apply Disjoint.symm
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd (mem_insert_self i s) (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have h := gain_mono β p A (s.biUnion P) (P i) hd'
    rw [sum_insert hi,biUnion_insert,show A ∪ (P i ∪ s.biUnion P) = (A ∪ s.biUnion P) ∪ P i by ac_rfl]
    linarith only [h,ih hs]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure
end
