module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Density
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Shells

@[expose] public section
noncomputable section

/-! A logarithmic size for diagrams before normalization.
The empty diagram has height zero. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

def depthEntry (F : Frame κ) (w : Family) : Option (Fin w.1) → ℝ
  | none => max 0 (log (breadth F.ratio.val w.2))
  | some i => -log (w.2 i).first

def height (F : Frame κ) (w : Family) := ⨆ i, depthEntry F w i

theorem measurable_height (F : Frame κ) : Measurable (height F) := by
  refine Flow.measurable_family fun n => ?_
  change Measurable fun x : Fin n → Item => ⨆ i, depthEntry F ⟨n,x⟩ i
  have hs : ∀ i : Option (Fin n), Measurable (fun x : Fin n → Item => depthEntry F ⟨n,x⟩ i) := by
    intro i
    cases i with
    | none => exact measurable_const.max (Real.measurable_log.comp (Flow.measurable_breadth _))
    | some i => exact (Real.measurable_log.comp
        (Item.measurable_first.comp (measurable_pi_apply i))).neg
  exact Measurable.iSup hs

theorem height_root (F : Frame κ) (w : Family) :
    max 0 (log (breadth F.ratio.val w.2)) ≤ height F w :=
  le_ciSup (Set.finite_range (depthEntry F w)).bddAbove none

theorem height_nonneg (F : Frame κ) (w : Family) : 0 ≤ height F w :=
  (le_max_left _ _).trans (height_root F w)

theorem low (F : Frame κ) (w : Family) (i : Fin w.1) :
    exp (-height F w) ≤ (w.2 i).first := by
  have h : -log (w.2 i).first ≤ height F w :=
    le_ciSup (Set.finite_range (depthEntry F w)).bddAbove (some i)
  exact (Real.le_log_iff_exp_le (w.2 i).first_pos).mp (by simpa only [neg_neg] using neg_le_neg h)

theorem high (F : Frame κ) (w : Family) :
    breadth F.ratio.val w.2 ≤ exp (height F w) := by
  rcases (Flow.breadth_nonneg F.ratio.val w.2).eq_or_lt with h|h
  · exact h.ge.trans (Real.exp_pos _).le
  exact (Real.log_le_iff_le_exp h).mp ((le_max_right _ _).trans (height_root F w))

theorem height_le {w : Family} {R : ℝ} (hp : 0 ≤ R)
    (hb : breadth F.ratio.val w.2 ≤ exp R)
    (hi : ∀ i, exp (-R) ≤ (w.2 i).first) : height F w ≤ R := by
  refine ciSup_le fun i => ?_
  cases i with
  | none =>
    refine max_le hp ?_
    rcases (Flow.breadth_nonneg F.ratio.val w.2).eq_or_lt with h|h
    · rw [← h,Real.log_zero]
      exact hp
    exact (Real.log_le_iff_le_exp h).mpr hb
  | some i =>
    change -log (w.2 i).first ≤ R
    simpa only [neg_neg] using neg_le_neg ((Real.le_log_iff_exp_le (w.2 i).first_pos).mpr (hi i))

theorem height_tone (t : F.Tone) : height F t.val.val ≤ Tree.scope F * F.size t := by
  refine height_le (mul_nonneg (Tree.scope_pos F).le (F.size_nonneg t))
    (t.val.property.2.2.le.trans ?_) (Tree.first_lower t)
  refine (Real.log_le_iff_le_exp F.period_pos).mp ?_
  exact (le_add_of_nonneg_left
    (inv_pos.mpr (mul_pos (Flow.gapRate_pos F.ratio.val) Volume.unitVolume_pos)).le).trans
      (le_mul_of_one_le_right (Tree.scope_pos F).le (Flow.expense_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Compare an arbitrary test family with a common diagram containing
a sphere at the origin of the test. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (clearance pad)
open Network.Flow.Room (Below)

variable {w v : Family} {q : Sphere} {y : Point 2} {H : ℝ}

theorem height_mono (h : Below F.ratio.val w v) : height F w ≤ height F v := by
  refine height_le (height_nonneg F v) (h.diameter.trans (high F v)) ?_
  intro i
  obtain ⟨k,hk⟩ := h i
  exact (low F v k).trans hk.first

theorem pad_low (F : Frame κ) (w : Family) (q : Sphere) :
    exp (-height F (pad w q)) ≤ q.2.val := by
  have h := low F (pad w q) (Flow.Room.tip w)
  rw [Flow.Room.tip_eq] at h
  exact h

theorem pad_high (F : Frame κ) (w : Family) (q : Sphere) :
    q.2.val ≤ exp (height F (pad w q)) :=
  (Flow.Room.tip_size w q _).trans (high _ _)

theorem deviation (F : Frame κ) (w : Family) (q : Sphere) (i : Fin w.1) :
    radius (q.1 - (w.2 i).center) ≤ exp (height F (pad w q)) := by
  obtain ⟨k,hk⟩ := Flow.Room.old_pad w q F.ratio.val i
  rw [hk.center]
  have h := Flow.distance_le_breadth F.ratio.val (pad w q).2 (Flow.Room.tip w) k
  rw [Flow.Room.tip_eq] at h
  exact h.trans (high F (pad w q))

/-- Every center and first scale of a diagram relative to a specified point. -/
def Boxed (R : ℝ) (x : Point 2) (w : Family) : Prop :=
  ∀ i, radius (x - (w.2 i).center) ≤ exp R ∧
    (w.2 i).first ∈ Set.Icc (exp (-R)) (exp R)

theorem boxed_pad (F : Frame κ) (w : Family) (q : Sphere) :
    Boxed (height F (pad w q)) q.1 w := by
  intro i
  obtain ⟨k,hk⟩ := Flow.Room.old_pad w q F.ratio.val i
  refine ⟨deviation F w q i,(low F _ k).trans hk.first,?_⟩
  refine (Item.first_le F.ratio_ge _).trans (hk.last.trans ?_)
  exact (Flow.last_le_breadth _ _ k).trans (high F (pad w q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A common bound on the logarithm of the insertion distance,
including diagrams with no item and hence clearance zero. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (clearance pad)
open Network.Flow.Room (Below)
variable {x y : Point 2} {R H : ℝ} {v w : Family} {q : Sphere}

theorem Boxed.mono (h : Boxed R x w) (hle : R ≤ H) : Boxed H x w := by
  intro i
  obtain ⟨hd,h₁,h₂⟩ := h i
  have e := Real.exp_le_exp.mpr hle
  exact ⟨hd.trans e,(Real.exp_le_exp.mpr (neg_le_neg hle)).trans h₁,h₂.trans e⟩

theorem Boxed.join (hv : Boxed R x v) (hw : Boxed R x w) :
    Boxed R x (Flow.join v w) := by
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [Flow.join,Fin.append_left] using hv j
  | right j => simpa only [Flow.join,Fin.append_right] using hw j

theorem Boxed.distance (h : Boxed R x w) (hR : 0 ≤ R) (hy : radius (y-x) ≤ exp R) :
    |log (clearance w y)| ≤ log 2 + R := by
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  by_cases hw : w.1 = 0
  · have : IsEmpty (Fin w.1) := by rw [hw]; infer_instance
    rw [clearance,iInf,Set.range_eq_empty,Real.sInf_empty,Real.log_zero,abs_zero]
    exact add_nonneg h₂ hR
  obtain ⟨i,hi⟩ := Flow.Room.nearest hw y
  have hp := Flow.Room.clearance_pos hw y
  obtain ⟨hd,h₁,h₃⟩ := h i
  refine abs_le.mpr ⟨(Real.le_log_iff_exp_le hp).mpr ?_,(Real.log_le_iff_le_exp hp).mpr ?_⟩
  · rw [hi]
    exact (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left h₂))).trans
      (h₁.trans (le_max_right _ _))
  rw [hi,Real.exp_add,Real.exp_log two_pos,two_mul]
  exact max_le ((Flow.Room.triangle _ x _).trans (add_le_add hy hd))
    (h₃.trans (le_add_of_nonneg_right (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A rescaling costs at most the absolute logarithm of its multiplier.
Keep that cost separate from the position of the origin. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Critical (Spacing)
open Network.Flow (resize pad leaf)
open scoped Topology

def Fits (R : ℝ) (q : Sphere) := |log q.2.val| ≤ R

variable {q : Sphere} {R H : ℝ}

theorem Fits.mono (h : Fits R q) (hle : R ≤ H) : Fits H q := le_trans h hle

theorem Fits.nonneg (h : Fits R q) : 0 ≤ R := (abs_nonneg _).trans h

theorem Fits.bounds (h : Fits R q) : q.2.val ∈ Set.Icc (exp (-R)) (exp R) :=
  ⟨(Real.le_log_iff_exp_le q.2.property).mp (abs_le.mp h).1,
    (Real.log_le_iff_le_exp q.2.property).mp (abs_le.mp h).2⟩

theorem fits_pad (F : Frame κ) (w : Family) (q : Sphere) : Fits (height F (pad w q)) q :=
  abs_le.mpr ⟨(Real.le_log_iff_exp_le q.2.property).mpr (pad_low F w q),
    (Real.log_le_iff_le_exp q.2.property).mpr (pad_high F w q)⟩

theorem Fits.resize (h : Fits R q) (a : Spacing) :
    Fits (|log a.val| + R) (Flow.resize a q) := by
  change |log (a.val * q.2.val)| ≤ _
  rw [Real.log_mul a.property.ne' q.2.property.ne']
  exact (abs_add_le _ _).trans (add_le_add le_rfl h)

theorem Fits.sink (h : Fits R q) (F : Frame κ) (n : ℕ) :
    Fits (R + n * log F.ratio.val) (F.sink n q) := by
  have hv := h.resize (Flow.dial F.ratio (-(n:ℤ)))
  have he : |log (Flow.dial F.ratio (-(n:ℤ))).val| = n * log F.ratio.val := by
    change |log (F.ratio.val ^ (-(n:ℤ)))| = _
    rw [zpow_neg,zpow_natCast,Real.log_inv,abs_neg,Real.log_pow,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge))]
  rw [he,add_comm] at hv
  exact hv

theorem Fits.ring (h : Fits R q) (n : ℕ) : Boxed R q.1 (Flow.ring q n) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    exact ⟨(Flow.Room.radial_zero q.1).le.trans (Real.exp_pos _).le,h.bounds⟩

theorem Fits.leaf (h : Fits R q) (c : Fin 2) : Boxed R q.1 (Flow.leaf (q,c)) :=
  fun _ => ⟨(Flow.Room.radial_zero q.1).le.trans (Real.exp_pos _).le,h.bounds⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
