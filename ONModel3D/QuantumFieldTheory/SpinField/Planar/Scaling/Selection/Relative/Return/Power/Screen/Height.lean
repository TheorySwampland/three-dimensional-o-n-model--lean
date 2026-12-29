module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Height
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common choice of shell heights pays for all local histories.
Its loss grows linearly with the number of centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen

open MeasureTheory Finset StatisticalMechanics Filter NonGaussian
open Scaling.Equator.Window
open Ramp (Panel)
open Stress.Fixed.Construction.Mesh.Root.Block
open Stress.Fixed.Construction.Mesh.Height.Minimum renaming cube → unitCube
open Recovery.Block
open Recovery.Block.Screen (clip cost localLaw wall)
open Recovery.Relay.Screen (Rectangular)
open Recovery.Block.Height (cap cap_ge Heights panel inside above local_wall resamples
  measurable_cost measurable_weight marginal)
open scoped ENNReal Classical

variable {ν : Ramp.Channel.State} {T Z : Finset Site} {m n r : ℕ} {L : ℝ}

abbrev LocalChoice (T : Finset Site) (r : ℕ) :=
  Σ c : ↥T, ↥(nearby T r c.val).powerset

set_option exponentiation.threshold 400 in
private theorem choice_card (hc : T.card ≤ m) (hT : Cover.bounded T r) :
    Fintype.card (LocalChoice T r) ≤ m * 2 ^ 343 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _c : ↥T, (2:ℕ) ^ 343 := sum_le_sum fun c _ => by
      rw [Fintype.card_coe, card_powerset]
      exact Nat.pow_le_pow_right (by decide) (nearby_card hT c.val)
    _ = T.card * 2 ^ 343 := by simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private def score (ν : Ramp.Channel.State) (r : ℕ) (L : ℝ) (Z : Finset Site)
    (k : LocalChoice T r) (p : Heights T n) :=
  ENNReal.ofReal (cost (localLaw k.1.val r) (boxSum ν r) k.1.val r
    ((Z ∪ Recovery.Block.Screen.region k.2.val r) ∩ move k.1.val (box (2*r)))
    (clip (panel r L p) (move k.1.val (box (2*r)))))

private theorem measurable_score (ν : Ramp.Channel.State) (hr : 0 < r)
    (L : ℝ) (n : ℕ) (Z : Finset Site) (k : LocalChoice T r) :
    Measurable (score (n := n) ν r L Z k) := by
  have he : move k.1.val (box (2*r)) ⊆ move k.1.val (box (7*r)) := inside (by omega)
  exact measurable_cost (resamples k.1.val hr) (inside (by omega))
    (local_wall k.1.val hr) (inter_subset_right.trans he) (inter_subset_right.trans he)
    (fun z _ => measurable_weight r n L z) (boxSum ν r)

private theorem bound {d : ℝ≥0∞} (hT : Cover.bounded T r) (ht : Rectangular T r Z)
    (hr : 0 < r) (hL : 1 ≤ L)
    (h : Band.Offered ν n (cap 343 n) (Band.margin n) L r d)
    (k : LocalChoice T r) (p : Heights T n) :
    (∫⁻ u in unitCube (Fin n), score ν r L Z k (Function.update p k.1 u)) ≤ d := by
  let c := k.1.val
  let P := move c (box r)
  let V := move c (box (2*r))
  let J := (Z ∪ Recovery.Block.Screen.region k.2.val r) ∩ V
  let S := Recovery.Block.Screen.region T (2*r) ∩ V
  let Y (u : Fin n → ℝ) := clip (panel r L (Function.update p k.1 u)) V
  have hv : V ⊆ move c (box (7*r)) := inside (by omega)
  have hl : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  have hU := (mem_powerset.mp k.2.property).trans (nearby_subset T r c)
  exact h c PhaseDiagram.XY.aligned 1 (Or.inl rfl) L le_rfl hl P (wall c r) J S
    (by rw [one_mul]) (by rw [one_mul]; exact above c r)
    (local_wall c hr) (inter_subset_right.trans hv)
    (ht c k.1.property _ hU) (inter_subset_right.trans hv)
    (@Band.start n) (@Band.stop n) (Recovery.Block.Height.slope c r L) Y (Band.layout n)
    (by rw [one_mul]; exact motion hT (zero_le_one.trans hL) p k.1)

private theorem select {d ε : ℝ} (hd : 0 ≤ d) (he : (Fintype.card (LocalChoice T r) : ℝ)*d < ε)
    (hr : 0 < r) (hT : Cover.bounded T r) (ht : Rectangular T r Z) (hL : 1 ≤ L)
    (h : Band.Offered ν n (cap 343 n) (Band.margin n) L r (ENNReal.ofReal d)) :
    ∃ p : Heights T n, ∀ k, score ν r L Z k p ≤ ENNReal.ofReal ε := by
  let π := Measure.pi (fun _ : ↥T => Recovery.Block.Height.law n)
  have hi : (∫⁻ p, ∑ k : LocalChoice T r, score ν r L Z k p ∂π) ≤
      ENNReal.ofReal ((Fintype.card (LocalChoice T r) : ℝ)*d) := by
    rw [lintegral_finsetSum _ (fun k _ => measurable_score ν hr L n Z k)]
    refine (sum_le_sum fun k _ => (marginal (measurable_score ν hr L n Z k) k.1
      (bound hT ht hr hL h k))).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have hl : ENNReal.ofReal ((Fintype.card (LocalChoice T r) : ℝ)*d) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hd)).mpr he
  by_contra! hf
  apply (hi.trans_lt hl).not_ge
  have hc : (∫⁻ _ : Heights T n, ENNReal.ofReal ε ∂π) = ENNReal.ofReal ε := by
    dsimp only [π]
    rw [lintegral_const,measure_univ,mul_one]
  refine hc.ge.trans (lintegral_mono fun p => ?_)
  obtain ⟨k,hk⟩ := hf p
  exact hk.le.trans (single_le_sum (f := fun j => score ν r L Z j p)
    (fun _ _ => zero_le) (mem_univ k))

theorem common {d ε : ℝ} (hc : T.card ≤ m) (hT : Cover.bounded T r)
    (ht : Rectangular T r Z) (hr : 0 < r) (hL : 1 ≤ L) (hd : 0 ≤ d) (hε : 0 < ε)
    (he : ((m * 2 ^ 343 : ℕ) : ℝ) * d < ε)
    (h : Band.Offered ν n (cap 343 n) (Band.margin n) L r (ENNReal.ofReal d)) :
    ∃ Y : Panel, Y.Fits (Recovery.Block.Screen.region T (2*r)) (cap 343 n * L) ∧ ∀ c ∈ T, ∀ U ⊆ T,
      cost (localLaw c r) (boxSum ν r) c r
        ((Z ∪ Recovery.Block.Screen.region U r) ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε := by
  have hcard : (Fintype.card (LocalChoice T r) : ℝ)*d < ε :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choice_card hc hT)) hd).trans_lt he
  obtain ⟨p,hp⟩ := select hd hcard hr hT ht hL h
  refine ⟨panel r L p, fits hT (zero_le_one.trans hL) p,?_⟩
  intro c hC U hU
  let U' := U ∩ nearby T r c
  have hJ : (Z ∪ Recovery.Block.Screen.region U r) ∩ move c (box (2*r)) =
      (Z ∪ Recovery.Block.Screen.region U' r) ∩ move c (box (2*r)) := by
    rw [union_inter_distrib_right, union_inter_distrib_right, near_history hU c]
  rw [hJ]
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    (hp ⟨⟨c,hC⟩,⟨U',mem_powerset.mpr inter_subset_right⟩⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen
end
