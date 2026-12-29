module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Slope.Compare
import Mathlib.Tactic.Linarith

/-! The same physical motion is applied to both the test and the
conditioning patch. The roof in the comparison keeps its floor fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Arm.Slot (charge mutual_left charge_nonneg)

variable {S : Finset Sweep.Site → ℝ} {X Y A B P : Set ℂ} {f : ℝ → ℝ}
    {a b W L t u s D : ℝ}

def shift (t : ℝ) (A : Set ℂ) : Set ℂ := (fun z : ℂ => z - ⟨0,t⟩) ⁻¹' A

theorem shift_rigid (t : ℝ) : Front.Rigid (fun z : ℂ => z - ⟨0,t⟩) :=
  ⟨-⟨0,t⟩,1,fun z => by simp [sub_eq_add_neg,add_comm]⟩

theorem window_shift (h : Sweep.Window A) (t : ℝ) : Sweep.Window (shift t A) :=
  preimage_window (shift_rigid t) h

theorem gain_shift (ht : TranslationInvariant S) (hx : Sweep.Window X)
    (ha : Sweep.Window A) (t : ℝ) : gain S (shift t X) (shift t A) = gain S X A :=
  gain_pull ht (shift_rigid t) hx ha

theorem Cut.shifted (h : Cut f A) (t : ℝ) :
    Cut (fun x => f x+t) (shift t A) := by
  refine ⟨h.measurable.preimage (measurable_id.sub measurable_const), ?_, ?_⟩
  · intro z hz
    apply h.below
    simpa only [Complex.sub_re,sub_zero,Complex.sub_im] using sub_lt_iff_lt_add.mpr hz
  intro z hz
  apply sub_le_iff_le_add.mp
  simpa only [Complex.sub_re,sub_zero,Complex.sub_im] using h.above (z-⟨0,t⟩) hz

def roof (W b : ℝ) (A : Set ℂ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < W ∧ b < z.im ∧ z ∈ A}

theorem Cut.window (h : Cut f A) (hj : ∀ x, f x ≤ D) (W b : ℝ) :
    Sweep.Window (roof W b A) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    h.measurable)),?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨W+max (-b) D,?_⟩
  rintro z ⟨hx,hw,hb,ha⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_pos hx]; exact hw.le) (abs_le.mpr ⟨?_,?_⟩))
  · exact (neg_le.mpr (le_max_left ..)).trans hb.le
  exact ((h.above z ha).trans (hj _)).trans (le_max_right ..)

def swept (W b L : ℝ) (A : Set ℂ) (t : ℝ) :=
  roof W b (shift (t*L) A)

theorem Cut.sweep (h : Cut f A) (hj : ∀ x, f x ≤ D) (W b L t : ℝ) :
    Sweep.Window (swept W b L A t) :=
  (h.shifted _).window (D := D+t*L) (fun x => add_le_add (hj x) le_rfl) W b

theorem Cut.mono (h : Cut f A) (hL : 0 < L) (W b : ℝ) (hst : s ≤ t) :
    swept W b L A s ⊆ swept W b L A t := by
  rcases hst.eq_or_lt with rfl|h'
  · exact Subset.rfl
  rintro z ⟨hx,hw,hi,ha⟩
  exact ⟨hx,hw,hi,(h.shifted _).below z (((h.shifted _).above z ha).trans_lt
    (add_lt_add_right (mul_lt_mul_of_pos_right h' hL) _))⟩

def reading (S : Finset Sweep.Site → ℝ) (W b L : ℝ) (A P : Set ℂ) (t : ℝ) :=
  mutualCost S (swept W b L A t) P

theorem Cut.read_mono (h : Cut f A) (hj : ∀ x, f x ≤ D) (hs : Submodular S)
    (hL : 0 < L) (hp : Sweep.Window P)
    (hd : ∀ z ∈ P, 0 < z.re → z.re < W → z.im ≤ b) :
    Monotone (reading S W b L A P) := by
  intro s t hst
  have ha := h.sweep hj W b L s
  have hb := h.sweep hj W b L t
  have he := mutual_left S ha hb hp
  rw [union_eq_right.mpr (h.mono hL W b hst)] at he
  exact (le_add_of_nonneg_right (charge_nonneg hs hb hp
    (disjoint_left.mpr fun z hz hu => (hd z hu hz.1 hz.2.1).not_gt hz.2.2.1))).trans_eq he.symm

theorem Cut.read_sub (h : Cut f A) (hj : ∀ x, f x ≤ D) (S : Finset Sweep.Site → ℝ)
    (hL : 0 < L) (W b : ℝ) (hp : Sweep.Window P) (hst : s ≤ t) :
    reading S W b L A P t - reading S W b L A P s =
      charge S (swept W b L A t \ swept W b L A s) (swept W b L A s) P := by
  have ha := h.sweep hj W b L s
  have hb := h.sweep hj W b L t
  have he := mutual_left S ha (hb.sdiff ha) hp
  rw [union_sdiff_cancel (h.mono hL W b hst)] at he
  unfold reading
  rw [he,add_sub_cancel_left]

def Allowance (S : Finset Sweep.Site → ℝ) (D : ℝ) : Prop :=
  ∀ {s L W a b : ℝ} {A C T : Set ℂ}, s ≤ L →
    Sweep.Window A → Sweep.Window C → Sweep.Window T → Ramp s L W a b A C T →
      charge S A C T ≤ D*(L/s)^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
