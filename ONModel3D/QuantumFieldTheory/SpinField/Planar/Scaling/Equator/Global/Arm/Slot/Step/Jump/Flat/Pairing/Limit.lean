module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Fee
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Exhaustion of the three free walls

Weak monotonicity supplies one lower bound independent of the three
cutoffs. In particular an iterated exhaustion by depth and right width
and a simultaneous exhaustion by equal widths have the same infimum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M : ℝ}

def base (S : Finset Sweep.Site → ℝ) (R e l r : ℝ) := ⨅ H, south S R e l r H

def roof (S : Finset Sweep.Site → ℝ) (R e l r : ℝ) := ⨅ H, north S R e l r H

def broad (S : Finset Sweep.Site → ℝ) (R e l : ℝ) := ⨅ H, ⨅ r, south S R e l r H

def full (S : Finset Sweep.Site → ℝ) (R e : ℝ) := ⨅ l, broad S R e l

def cover (S : Finset Sweep.Site → ℝ) (R e : ℝ) := ⨅ l, roof S R e l l

private def boundBelow (S : Finset Sweep.Site → ℝ) (R e : ℝ) :=
  average S ∅ - average S (bar R e ∪ ∅)

private theorem low (he : ExteriorMonotone S) (R e l r H : ℝ) :
    boundBelow S R e ≤ south S R e l r H :=
  Buffer.reverse he (window_bar ..) (window_lower ..)
    ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩ (disjoint_lower ..) (disjoint_empty _).symm

private theorem high (he : ExteriorMonotone S) (R e l r H : ℝ) :
    boundBelow S R e ≤ north S R e l r H :=
  Buffer.reverse he (window_bar ..) ((window_upper ..).sdiff (window_bar ..))
    ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩
    (disjoint_left.mpr fun _ hx hd => hd.2 hx) (disjoint_empty _).symm

private theorem bounded {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : BddBelow (range f) := by
  refine ⟨a,?_⟩
  rintro _ ⟨x,rfl⟩
  exact h x

theorem base_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e l r : ℝ) :
    Tendsto (south S R e l r) atTop (𝓝 (base S R e l r)) :=
  tendsto_atTop_ciInf (fun _ _ h => south_mono hs.submod le_rfl le_rfl h R e)
    (bounded (low he R e l r))

theorem roof_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e l r : ℝ) :
    Tendsto (north S R e l r) atTop (𝓝 (roof S R e l r)) :=
  tendsto_atTop_ciInf (fun _ _ h => north_mono hs.submod le_rfl le_rfl h R e)
    (bounded (high he R e l r))

theorem right_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e l H : ℝ) :
    Tendsto (fun r => south S R e l r H) atTop (𝓝 (⨅ r, south S R e l r H)) :=
  tendsto_atTop_ciInf (fun _ _ h => south_mono hs.submod le_rfl h le_rfl R e)
    (bounded (fun r => low he R e l r H))

theorem broad_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e l : ℝ) :
    Tendsto (fun H => ⨅ r, south S R e l r H) atTop (𝓝 (broad S R e l)) := by
  refine tendsto_atTop_ciInf ?_ (bounded (a := boundBelow S R e)
    (fun H => le_ciInf fun r => low he R e l r H))
  intro H H' h
  exact le_of_tendsto_of_tendsto (right_tendsto hs he R e l H')
    (right_tendsto hs he R e l H) (.of_forall fun _ => south_mono hs.submod le_rfl le_rfl h R e)

private theorem base_low (he : ExteriorMonotone S) (R e l r : ℝ) :
    boundBelow S R e ≤ base S R e l r :=
  le_ciInf (low he R e l r)

private theorem broad_low (he : ExteriorMonotone S) (R e l : ℝ) :
    boundBelow S R e ≤ broad S R e l :=
  le_ciInf fun H => le_ciInf fun r => low he R e l r H

theorem base_le (he : ExteriorMonotone S) (R e l r H : ℝ) :
    base S R e l r ≤ south S R e l r H :=
  ciInf_le (bounded (low he R e l r)) H

theorem broad_le (he : ExteriorMonotone S) (R e l r : ℝ) :
    broad S R e l ≤ base S R e l r := by
  refine le_ciInf fun H => ?_
  have h : ∀ E, boundBelow S R e ≤ ⨅ x, south S R e l x E :=
    fun E => le_ciInf fun x => low he R e l x E
  exact (ciInf_le (bounded h) H).trans (ciInf_le (bounded fun x => low he R e l x H) r)

theorem full_le (he : ExteriorMonotone S) (R e l : ℝ) :
    full S R e ≤ broad S R e l :=
  ciInf_le (bounded (broad_low he R e)) l

theorem full_add_cover_le (he : ExteriorMonotone S) (R e W H : ℝ) :
    full S R e + cover S R e ≤ one S W H R e := by
  rw [one_eq]
  have h : ∀ l, boundBelow S R e ≤ roof S R e l l :=
    fun l => le_ciInf (high he R e l l)
  exact add_le_add (((full_le he R e W).trans (broad_le he R e W W)).trans (base_le he R e W W H))
    ((ciInf_le (bounded h) W).trans (ciInf_le (bounded (high he R e W W)) H))

theorem base_mono (hs : StripEntropy S b) (he : ExteriorMonotone S) {l' r' : ℝ}
    (hl : l ≤ l') (hr : r ≤ r') (R e : ℝ) :
    base S R e l' r' ≤ base S R e l r :=
  le_of_tendsto_of_tendsto (base_tendsto hs he R e l' r') (base_tendsto hs he R e l r)
    (.of_forall fun _ => south_mono hs.submod hl hr le_rfl R e)

theorem wide_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e l : ℝ) :
    Tendsto (base S R e l) atTop (𝓝 (broad S R e l)) := by
  have heq : broad S R e l = ⨅ r, base S R e l r := by
    refine le_antisymm (le_ciInf (broad_le he R e l)) ?_
    refine le_ciInf fun H => le_ciInf fun r => ?_
    exact (ciInf_le (bounded (base_low he R e l)) r).trans (base_le he R e l r H)
  rw [heq]
  exact tendsto_atTop_ciInf (fun _ _ h => base_mono hs he le_rfl h R e)
    (bounded (base_low he R e l))

theorem full_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e : ℝ) :
    Tendsto (broad S R e) atTop (𝓝 (full S R e)) := by
  refine tendsto_atTop_ciInf ?_ (bounded (broad_low he R e))
  intro l l' h
  exact le_of_tendsto_of_tendsto (wide_tendsto hs he R e l') (wide_tendsto hs he R e l)
    (.of_forall fun _ => base_mono hs he h le_rfl R e)

theorem diagonal_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e : ℝ) :
    Tendsto (fun l => base S R e l l) atTop (𝓝 (full S R e)) := by
  have hb := bounded fun l => base_low he R e l l
  have heq : full S R e = ⨅ l, base S R e l l := by
    refine le_antisymm (le_ciInf fun l => (full_le he R e l).trans (broad_le he R e l l)) ?_
    refine le_ciInf fun l => ge_of_tendsto (wide_tendsto hs he R e l) ?_
    filter_upwards [eventually_ge_atTop l] with r hr
    exact (ciInf_le hb r).trans (base_mono hs he hr le_rfl R e)
  rw [heq]
  exact tendsto_atTop_ciInf (fun _ _ h => base_mono hs he h h R e) hb

theorem cover_tendsto (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e : ℝ) :
    Tendsto (fun l => roof S R e l l) atTop (𝓝 (cover S R e)) := by
  have h : ∀ l, boundBelow S R e ≤ roof S R e l l :=
    fun l => le_ciInf (high he R e l l)
  refine tendsto_atTop_ciInf ?_ (bounded h)
  intro l l' hl
  exact le_of_tendsto_of_tendsto (roof_tendsto hs he R e l' l') (roof_tendsto hs he R e l l)
    (.of_forall fun _ => north_mono hs.submod hl hl le_rfl R e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
