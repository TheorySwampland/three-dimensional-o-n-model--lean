module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Definition
import Mathlib.Tactic.Linarith

/-! Choose heights simultaneously for each disclosed family of cubes with the same planar record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open MeasureTheory Filter Finset StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum)
open Equator.Window
open Ramp (Panel Label truth sites)
open UniqueCFT.Entropy (cmi)
open Recovery.Relay.Screen (Rectangular)
open Surface.Sheet.Screen (measurable_cost)
open Surface.Sheet (window_region)
open Planar.Recovery.Block.Screen (clip cost region wall Separates)
open scoped Classical ENNReal
open Stress.Fixed.Construction.Mesh.Height.Minimum renaming cube → unitCube
open Stress.Fixed.Construction.Mesh.Root.Block
open Planar.Recovery.Block.Height (Choice Heights panel cap cap_ge slope inside local_wall above
  measurable_weight fits motion select choice_bound)

def Offer : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ L θ : ℝ, 0 < L ∧ 0 < θ ∧
    ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ) * Thermal.m β ≤ θ →
    ∀ T : Finset Site, T.card ≤ m → ∀ Z : Finset Site, Rectangular T r Z →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ c ∈ T, ∀ U ⊆ T,
        cost (XY.freeLaw β (move c (box (20*r)))) (boxSum (XY.freeState β) r) c r
          ((Z ∪ region U r) ∩ move c (box (2*r))) (Planar.Recovery.Block.Screen.clip Y (move c (box (2*r)))) ≤ ε

def Uniform : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ L θ : ℝ, 0 < L ∧ 0 < θ ∧
    ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ θ →
    ∀ T : Finset Site, T.card ≤ m → ∀ Z : Finset Site, Rectangular T r Z →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ A B D : Finset Site, Separates T r A B D →
        cmi (Ramp.White.H (XY.freeState β) (boxSum (XY.freeState β) r))
          (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε

variable {m n r : ℕ} {L d ε : ℝ} {T Z : Finset Site} {β : Length.Band}

def score (β : Length.Band) (r : ℕ) (L : ℝ) (Z : Finset Site) (k : Choice T) (p : Heights T n) :=
  ENNReal.ofReal (cost (XY.freeLaw β (move k.1.val (box (20*r)))) (boxSum (XY.freeState β) r) k.1.val r
    ((Z ∪ region k.2.val r) ∩ move k.1.val (box (2*r)))
    (Planar.Recovery.Block.Screen.clip (panel r L p) (move k.1.val (box (2*r)))))

/-- For one fixed center, vary just its shell heights. All other
precisions are fixed terms in the white observation. -/
private theorem bound {d : ℝ≥0∞} (hc : T.card ≤ m) (ht : Rectangular T r Z)
    (hr : 0 < r) (hL : 1 ≤ L)
    (h : Detect.Mesh.Root.Block.Band.Offered β (XY.freeState β) n (cap m n) (Band.margin n) L r d)
    (k : Choice T) (p : Heights T n) :
    (∫⁻ u in unitCube (Fin n), score β r L Z k (Function.update p k.1 u)) ≤ d := by
  let c := k.1.val
  let P := move c (box r)
  let V := move c (box (2*r))
  let J := (Z ∪ region k.2.val r) ∩ V
  let S := region T (2*r) ∩ V
  let Y (u : Fin n → ℝ) := Planar.Recovery.Block.Screen.clip (panel r L (Function.update p k.1 u)) V
  have hv : V ⊆ move c (box (7*r)) := inside (by omega)
  have hl : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  exact h c PhaseDiagram.XY.aligned 1 (Or.inl rfl) L le_rfl hl P (wall c r) J S
    (by rw [one_mul])
    (by rw [one_mul]; exact above c r) (local_wall c hr) (inter_subset_right.trans hv)
    (ht c k.1.property _ (mem_powerset.mp k.2.property)) (inter_subset_right.trans hv)
    (@Band.start n) (@Band.stop n) (slope c r L) Y (Band.layout n)
    (by rw [one_mul]; exact motion hc (zero_le_one.trans hL) r p k.1)

private theorem measurable_score (β : Length.Band) (hr : 0 < r)
    (L : ℝ) (n : ℕ) (Z : Finset Site) (k : Choice T) : Measurable (score (n := n) β r L Z k) := by
  have he : move k.1.val (box (2*r)) ⊆ move k.1.val (box (7*r)) := inside (by omega)
  have hh := window_region β hr (Subset.refl (move k.1.val (box (20*r)))) XY.aligned
  exact measurable_cost (v := fun p : Heights T n => Planar.Recovery.Block.Height.weight r L p)
    (P := move k.1.val (box r)) (J := (Z ∪ region k.2.val r) ∩ move k.1.val (box (2*r)))
    (W := region T (2*r) ∩ move k.1.val (box (2*r))) (hh _ (Subset.refl _)).window (inside (by omega))
    (local_wall k.1.val hr) (inter_subset_right.trans he) (inter_subset_right.trans he)
    (fun z _ => measurable_weight r n L z) (boxSum (XY.freeState β) r)

/-- This one panel serves every order of disclosure. -/
private theorem common (hc : T.card ≤ m) (ht : Rectangular T r Z) (hr : 0 < r)
    (hL : 1 ≤ L) (hd : 0 ≤ d) (hε : 0 < ε) (he : ((m * 2 ^ m : ℕ) : ℝ) * d < ε)
    (h : Detect.Mesh.Root.Block.Band.Offered β (XY.freeState β) n (cap m n) (Band.margin n) L r (ENNReal.ofReal d)) :
    ∃ Y : Ramp.Panel, Y.Fits (region T (2*r)) (cap m n * L) ∧ ∀ c ∈ T, ∀ U ⊆ T,
      cost (XY.freeLaw β (move c (box (20*r)))) (boxSum (XY.freeState β) r) c r
        ((Z ∪ region U r) ∩ move c (box (2*r))) (Planar.Recovery.Block.Screen.clip Y (move c (box (2*r)))) ≤ ε := by
  have hcard : (Fintype.card (Choice T) : ℝ) * d < ε :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choice_bound hc)) hd).trans_lt he
  obtain ⟨p,hp⟩ := select (score (T := T) (n := n) β r L Z)
    (measurable_score β hr L n Z) hd hcard (bound hc ht hr hL h)
  refine ⟨panel r L p, fits hc (zero_le_one.trans hL) r p, ?_⟩
  intro c hC U hU
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    (hp (⟨c,hC⟩,⟨U,mem_powerset.mpr hU⟩))

set_option maxHeartbeats 430000 in
theorem offer (ht : Current.BoundedTwist) : Offer := by
  obtain ⟨n,_,h⟩ := Detect.Mesh.Root.Block.shellAverage ht
  intro m ε hε
  let e := ε / (((m * 2 ^ m : ℕ) : ℝ) + 1)
  have he : 0 < e := by unfold e; positivity
  have he' : ((m * 2^m : ℕ):ℝ) * e < ε := by
    have he₁ : ((m * 2^m : ℕ):ℝ) < ((m * 2^m : ℕ):ℝ) + 1 := by linarith
    refine (mul_lt_mul_of_pos_right he₁ he).trans_eq (mul_div_cancel₀ _ (by positivity))
  obtain ⟨L,hL,θ,hθ,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (h (cap m n) (cap_ge m n) (Band.margin n) (Band.margin_pos n) e he)).exists
  refine ⟨cap m n * L,θ,mul_pos (zero_lt_one.trans_le (cap_ge m n)) (zero_lt_one.trans_le hL),hθ,?_⟩
  filter_upwards [hr,eventually_gt_atTop 0] with r hR hr₀
  intro β hm T hc Z hb
  exact common (β := β) (n := n) hc hb hr₀ hL he.le hε he' (hR β _ (Detect.Row.of_band β) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
end
