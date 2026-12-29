module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height
import Mathlib.Tactic.Positivity

/-! Select common shell heights after fixing the plane record. Its
intersection with the current cube is included in every local truth
record used by the shell estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open MeasureTheory Finset StatisticalMechanics Filter
open Critical NonGaussian Scaling.Equator.Window
open Ramp (Panel)
open Stress.Fixed.Construction.Mesh.Root.Block
open Stress.Fixed.Construction.Mesh.Height.Minimum renaming cube → unitCube
open Recovery.Block.Screen (region clip cost localLaw wall)
open Recovery.Block.Height (cap cap_ge Choice choice_bound Heights panel slope fits inside
  above local_wall resamples measurable_cost measurable_weight motion select)
open scoped ENNReal Classical

variable {ν : Ramp.Channel.State} {T Z : Finset Site} {m n r : ℕ} {L : ℝ}

def Offer (ν : Ramp.Channel.State) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ r : ℕ in atTop, ∀ T : Finset Site, T.card ≤ m →
      ∀ Z : Finset Site, Rectangular T r Z →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ c ∈ T, ∀ U ⊆ T,
        cost (localLaw c r) (boxSum ν r) c r
          ((Z ∪ region U r) ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε

private def score (ν : Ramp.Channel.State) (r : ℕ) (L : ℝ) (Z : Finset Site)
    (k : Choice T) (p : Heights T n) :=
  ENNReal.ofReal (cost (localLaw k.1.val r) (boxSum ν r) k.1.val r
    ((Z ∪ region k.2.val r) ∩ move k.1.val (box (2*r)))
    (clip (panel r L p) (move k.1.val (box (2*r)))))

private theorem measurable_score (ν : Ramp.Channel.State) (hr : 0 < r)
    (L : ℝ) (n : ℕ) (Z : Finset Site) (k : Choice T) :
    Measurable (score (n := n) ν r L Z k) := by
  have he : move k.1.val (box (2*r)) ⊆ move k.1.val (box (7*r)) := inside (by omega)
  exact measurable_cost (resamples k.1.val hr) (inside (by omega))
    (local_wall k.1.val hr) (inter_subset_right.trans he) (inter_subset_right.trans he)
    (fun z _ => measurable_weight r n L z) (boxSum ν r)

private theorem bound {d : ℝ≥0∞} (hc : T.card ≤ m) (ht : Rectangular T r Z)
    (hr : 0 < r) (hL : 1 ≤ L)
    (h : Band.Offered ν n (cap m n) (Band.margin n) L r d)
    (k : Choice T) (p : Heights T n) :
    (∫⁻ u in unitCube (Fin n), score ν r L Z k (Function.update p k.1 u)) ≤ d := by
  let c := k.1.val
  let P := move c (box r)
  let V := move c (box (2*r))
  let J := (Z ∪ region k.2.val r) ∩ V
  let S := region T (2*r) ∩ V
  let Y (u : Fin n → ℝ) := clip (panel r L (Function.update p k.1 u)) V
  have hv : V ⊆ move c (box (7*r)) := inside (by omega)
  have hl : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  exact h c PhaseDiagram.XY.aligned 1 (Or.inl rfl) L le_rfl hl P (wall c r) J S
    (by rw [one_mul])
    (by rw [one_mul]; exact above c r) (local_wall c hr) (inter_subset_right.trans hv)
    (ht c k.1.property _ (mem_powerset.mp k.2.property)) (inter_subset_right.trans hv)
    (@Band.start n) (@Band.stop n) (slope c r L) Y (Band.layout n)
    (by rw [one_mul]; exact motion hc (zero_le_one.trans hL) r p k.1)

private theorem common {d ε : ℝ} (hc : T.card ≤ m) (ht : Rectangular T r Z) (hr : 0 < r)
    (hL : 1 ≤ L) (hd : 0 ≤ d) (hε : 0 < ε) (he : ((m * 2 ^ m : ℕ) : ℝ) * d < ε)
    (h : Band.Offered ν n (cap m n) (Band.margin n) L r (ENNReal.ofReal d)) :
    ∃ Y : Panel, Y.Fits (region T (2*r)) (cap m n * L) ∧ ∀ c ∈ T, ∀ U ⊆ T,
      cost (localLaw c r) (boxSum ν r) c r
        ((Z ∪ region U r) ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε := by
  have hcard : (Fintype.card (Choice T) : ℝ) * d < ε :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choice_bound hc)) hd).trans_lt he
  obtain ⟨p,hp⟩ := select (score (T := T) (n := n) ν r L Z)
    (measurable_score ν hr L n Z) hd hcard (bound hc ht hr hL h)
  refine ⟨panel r L p, fits hc (zero_le_one.trans hL) r p, ?_⟩
  intro c hC U hU
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    (hp (⟨c,hC⟩,⟨U,mem_powerset.mpr hU⟩))

theorem offer (hA : Ramp.Shell.Average ν) : Offer ν := by
  obtain ⟨n,_,h⟩ := hA
  intro m ε hε
  obtain ⟨C,hC,hB⟩ := h (cap m n) (cap_ge m n) (Band.margin n) (Band.margin_pos n)
  let N := ((m * 2 ^ m : ℕ) : ℝ)
  obtain ⟨L,hL,hcost,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_gt_atTop (N * C / ε)).and hB)).exists
  have hL₀ := zero_lt_one.trans_le hL
  have he : N * (C / L) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hL₀, mul_comm ε]
    exact (div_lt_iff₀ hε).mp hcost
  refine ⟨cap m n * L, mul_pos (zero_lt_one.trans_le (cap_ge m n)) hL₀, ?_⟩
  filter_upwards [hr, eventually_gt_atTop 0] with r hR hr₀ T hc Z ht
  exact common hc ht hr₀ hL (div_pos hC hL₀).le hε he
    (show Band.Offered ν n (cap m n) (Band.margin n) L r (ENNReal.ofReal (C/L)) from hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
