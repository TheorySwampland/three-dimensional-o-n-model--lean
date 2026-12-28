module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Weight

/-! Resolve the actual missing-sign event on the annulus into its
conditional table weights. Either rim can be used to read the sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open Thermal.Ring (inner)
open Bond (Sample)
open scoped Classical

variable {B K n : ℕ} {p : Wall.Pair} {J : LatticeBond → ℝ}

/-- The rim facing the deleted wall. The Boolean denotes the surviving
wall, so true here selects the inner rim. -/
def gate (B K n : ℕ) (e : Bool) : Finset Site :=
  if e then (annulus B K n).filter fun x => ‖x‖ ≤ inner B K * n / B + 1
  else (annulus B K n).filter fun x => (B : ℝ) * n ≤ ‖x‖ + 1

theorem gate_subset (B K n : ℕ) (e : Bool) : gate B K n e ⊆ annulus B K n := by
  cases e <;> exact Finset.filter_subset _ _

theorem gate_disjoint (hg : Wall.Geometry p B K n) (e : Bool) :
    Disjoint (gate B K n e) (gate B K n (!e)) := by
  have hb : (3 : ℝ) ≤ B := by
    have := hg.collar
    exact_mod_cast (show 3 ≤ B by omega)
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hg.fits.outer_steps
  have h : Disjoint (gate B K n true) (gate B K n false) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hi : ‖x‖ ≤ inner B K * n / B + 1 := (Finset.mem_filter.mp hx).2
    have ho : (B : ℝ) * n ≤ ‖x‖ + 1 := (Finset.mem_filter.mp hy).2
    have hu := div_le_self (show 0 ≤ inner B K * n by linarith only [inner_steps hg])
      (show (1 : ℝ) ≤ B by linarith only [hb])
    linarith only [hi, ho, hu, inner_small hg, radius_lt hg, hn,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]
  cases e
  · exact h.symm
  · exact h

def key (j : Bool × Bool) : Leg := (finTwoEquiv.symm j.1, j.2)

theorem miss_iff (j : Bool × Bool) (ω : Sample) :
    ω ∈ miss B K n j ↔
      Absent (Bond.restrict (annulus B K n) ω) (key j) (gate B K n true) (gate B K n false) ω.1 := by
  change (¬ Crossing B K n (key j) ω) ↔ _
  constructor
  · intro h x hx hs
    obtain ⟨hu, y, hv, hxy⟩ := mem_contacts.mp hx
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hv
    exact h ⟨x, hx, hx', hs, y, hy, hy', Bond.label_eq.mpr hxy⟩
  · rintro ha ⟨x, hx, hx', hs, y, hy, hy', hxy⟩
    exact ha x (mem_contacts.mpr ⟨Finset.mem_filter.mpr ⟨hx,hx'⟩, y,
      Finset.mem_filter.mpr ⟨hy,hy'⟩, Bond.label_eq.mp hxy⟩) hs

def prediction (J : LatticeBond → ℝ) (B K n : ℕ) (j : Bool × Bool)
    (σ : SpinConfiguration 2) : ℝ :=
  (Bond.kernel J σ).real (miss B K n j)

theorem prediction_eq (hJ : 0 ≤ J) (B K n : ℕ) (j : Bool × Bool) (e : Bool)
    (σ : SpinConfiguration 2) :
    prediction J B K n j σ =
      ∑ w : BondState (annulus B K n), portion J w (key j) (gate B K n e) (gate B K n (!e)) σ := by
  let A := annulus B K n
  let U := gate B K n true
  let V := gate B K n false
  let S := Finset.univ.filter fun w : BondState A => Absent w (key j) U V σ
  let F (w : BondState A) := Bond.restrict A ⁻¹' {w}
  have hd : Set.PairwiseDisjoint (↑S) F := by
    intro u _ v _ hu
    exact Set.disjoint_left.mpr fun ω h h' => hu
      ((show Bond.restrict A ω = u from h).symm.trans (show Bond.restrict A ω = v from h'))
  have hm (w : BondState A) (_ : w ∈ S) : MeasurableSet (F w) :=
    Bond.measurable_restrict A (measurableSet_singleton _)
  have he : miss B K n j =ᵐ[Bond.kernel J σ] ⋃ w ∈ S, F w := by
    filter_upwards [Bond.keeps J σ] with ω hω
    rw [miss_iff, hω]
    simp [F, S, A, U, V]
  rw [prediction, measureReal_congr he, measureReal_biUnion_finset hd hm]
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if Absent w (key j) U V σ then
    (Bond.kernel J σ).real (Bond.restrict A ⁻¹' {w}) else 0) = _
  rw [Bond.cylinder hJ]
  change portion J w (key j) U V σ = _
  cases e
  · exact portion_swap _ _ _ _ _ _
  · rfl

theorem continuous_prediction (hJ : 0 ≤ J) (hg : Wall.Geometry p B K n) (j : Bool × Bool) :
    Continuous (prediction J B K n j) := by
  simp only [show prediction J B K n j = fun σ => _ from
    funext (prediction_eq hJ B K n j true)]
  exact continuous_finsetSum _ fun w _ => continuous_portion (gate_disjoint hg true) hJ w _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
