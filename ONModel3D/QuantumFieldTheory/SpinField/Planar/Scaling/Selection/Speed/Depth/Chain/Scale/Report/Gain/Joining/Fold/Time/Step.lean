module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Answer

@[expose] public section
noncomputable section

/-! Average over the actual finite set of references. The number of
points can vary with the measured diagram. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Finset

def mix (d : P → ℕ) (T : Slots (P × ℕ)) (p : Wide × ℤ × P) : ℝ :=
  (d p.2.2 : ℝ)⁻¹ * ∑ i ∈ range (d p.2.2), T (p.1,p.2.1,p.2.2,i)

variable {d : P → ℕ}

theorem measurable_mix (hd : Measurable d) (T : Slots (P × ℕ)) : Measurable (mix d T) := by
  let f (z : (Wide × ℤ × P) × ℕ) :=
    (z.2:ℝ)⁻¹ * ∑ i ∈ range z.2, T (z.1.1,z.1.2.1,z.1.2.2,i)
  have hf : Measurable f := by
    refine measurable_from_prod_countable_left fun n => ?_
    change Measurable fun p : Wide × ℤ × P =>
      (n:ℝ)⁻¹ * ∑ i ∈ range n, T (p.1,p.2.1,p.2.2,i)
    refine Measurable.const_mul (Finset.measurable_fun_sum (range n) fun i _ => ?_) _
    exact (Table.measurable T).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
  exact hf.comp (measurable_id.prodMk (hd.comp (measurable_snd.comp measurable_snd)))

theorem mix_bound (hp : ∀ p, 0 < d p) (T : Slots (P × ℕ)) (p : Wide × ℤ × P) :
    ‖mix d T p‖ ≤ ‖T‖ := by
  have hv : 0 < (d p.2.2:ℝ) := Nat.cast_pos.mpr (hp p.2.2)
  rw [mix,norm_mul,Real.norm_of_nonneg (inv_pos.mpr hv).le,inv_mul_le_iff₀ hv]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s := range (d p.2.2)) fun i _ => Table.norm_eval_le T (p.1,p.2.1,p.2.2,i))

def mixer (hd : Measurable d) (hp : ∀ p, 0 < d p) :
    Slots (P × ℕ) →L[ℝ] Slots P :=
  LinearMap.mkContinuous
    { toFun := fun T => Table.ofBound (mix d T) (measurable_mix hd T) ‖T‖ (mix_bound hp T)
      map_add' := fun T S => by
        ext p
        change mix d (T+S) p = mix d T p + mix d S p
        simp only [mix,← Table.eval_apply,map_add,Finset.sum_add_distrib,mul_add]
      map_smul' := fun a T => by
        ext p
        change mix d (a • T) p = a * mix d T p
        simp only [mix,← Table.eval_apply,map_smul,smul_eq_mul,← Finset.mul_sum]
        exact mul_left_comm _ _ _ } 1 fun T => by
    rw [one_mul]
    exact (Table.norm_le (norm_nonneg T)).mpr (mix_bound hp T)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! When every choice of reference reads the same observable,
averaging the shifted rows preserves its scalar sum exactly. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Finset

variable {d : P → ℕ} {b : P → ℝ} {S : F.Quantity o P}

def Timed.blend (hd : Measurable d) (hp : ∀ p, 0 < d p)
    (h : Timed F τ (b ∘ Prod.fst) (S.pull (Prod.fst : P × ℕ → P) measurable_fst)) :
    Timed F τ b S where
  map T := mixer hd hp (h.map T)
  analytic := ((mixer hd hp).analyticAt _).comp h.analytic
  sum T u p := by
    have hx (i : ℕ) : HasSum (fun n : ℤ => τ^n.natAbs * b p * h.map T (u,n,p,i))
        (S.map T (u,p)) := by
      have he := h.sum T u (p,i)
      change HasSum _ (1 * S.map T (u,p)) at he
      rw [one_mul] at he
      exact he
    have ht := (hasSum_sum (s := range (d p)) (fun i _ => hx i)).mul_left (d p:ℝ)⁻¹
    have hne : (d p:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hp p)).ne'
    rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hne] at ht
    refine ht.congr_fun fun n => ?_
    change τ^n.natAbs * b p * mix d (h.map T) (u,n,p) = _
    rw [mix,mul_left_comm (τ^n.natAbs * b p),Finset.mul_sum]

variable {δ : ℝ} {R : P → ℝ} {q : P × ℕ → Flow.Sphere}

def Flat.references (h : Flat (discount F δ) S) (hδ : Margin F δ)
    (hd : Measurable d) (hp : ∀ p, 0 < d p)
    (hq : Measurable q) (hR : Measurable R)
    (hf : ∀ p, Fits (R p.1) (q p)) :
    Timed F (discount F δ) (fun p => Real.exp (δ * R p)) S :=
  Timed.blend hd hp (Flat.onSphere (h.pull Prod.fst measurable_fst) hδ hq
    (hR.comp measurable_fst) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! For the change of normalization there is one reference at each
magnetic point. A diagram without points has zero coefficient
on this branch, so the averaging operator can use the unit sphere. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Hulled Sphere slot sift)
open Real (log exp)

def magnetic (w : Family) : Family :=
  sift ({p | p.2.marks = 0} : Set (Unit × Item)) () w

theorem measurable_magnetic : Measurable magnetic := by
  have h : MeasurableSet ({p | p.2.marks = 0} : Set (Unit × Item)) :=
    (Item.measurable_marks.comp measurable_snd) (measurableSet_singleton 0)
  exact (Flow.measurable_sift h).comp (measurable_id.prodMk (measurable_const (a := ())))

def reference (w : Family) (n : ℕ) : Sphere :=
  let i := slot (magnetic w) (Nat.pair n 0)
  (i.center,i.scaleOf)

theorem measurable_reference : Measurable fun p : Family × ℕ => reference p.1 p.2 := by
  refine measurable_from_prod_countable_left fun n => ?_
  have h := (Flow.measurable_slot (Nat.pair n 0)).comp measurable_magnetic
  exact (Item.measurable_center.comp h).prodMk (Item.measurable_first.subtype_mk.comp h)

theorem fits_reference (F : Frame κ) (p : Hulled) (n : ℕ) :
    Fits (extent F p) (reference p.1 n) := by
  change |log (slot (magnetic p.1) (Nat.pair n 0)).first| ≤ _
  by_cases hn : n < (magnetic p.1).1
  · let j : Fin (magnetic p.1).1 := ⟨n,hn⟩
    let i := Flow.Room.back ({p | p.2.marks = 0} : Set (Unit × Item)) () p.1 j
    rw [Flow.Room.slot_eq (magnetic p.1) j 0]
    have hs := ((boxed_pad F p.1 p.2 i).2)
    have hp := (p.1.2 i).first_pos
    exact abs_le.mpr ⟨(Real.le_log_iff_exp_le hp).mpr hs.1,
      (Real.log_le_iff_le_exp hp).mpr hs.2⟩
  have hm : ¬(Nat.unpair (Nat.pair n 0)).1 < (magnetic p.1).1 := by
    simpa only [Nat.unpair_pair] using hn
  rw [Flow.slot,dite_eq_right hm]
  change |log 1| ≤ _
  rw [Real.log_one,abs_zero]
  exact height_nonneg _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A finite interval of consecutive unit changes has no loss
depending on the input diagram. The zero-length case is used only
under a zero coefficient in the response. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {a b : P → ℝ} {S Y : F.Quantity o P}

def earlier (m : ℕ) (p : P × ℕ) : ℤ := -((min p.2 m : ℕ) : ℤ)

theorem earlier_measurable (m : ℕ) : Measurable (earlier (P := P) m) :=
  (measurable_from_nat (f := fun n : ℕ => -((min n m : ℕ) : ℤ))).comp measurable_snd

omit [MeasurableSpace P] in
theorem earlier_cost (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) (p : P × ℕ) :
    |cost τ (earlier m) p| ≤ (τ^m)⁻¹ := by
  rw [cost,earlier,Int.natAbs_neg,Int.natAbs_natCast,
    abs_of_pos (inv_pos.mpr (pow_pos hτ.1 _))]
  exact (inv_le_inv₀ (pow_pos hτ.1 _) (pow_pos hτ.1 _)).mpr
    (pow_le_pow_of_le_one hτ.1.le hτ.2.le (min_le_right _ _))

def Flat.steps (h : Flat τ S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) : Flat τ S := by
  let d : P → ℕ := fun _ => max 1 m
  have hp : ∀ p, 0 < d p := fun _ => Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hx := (h.pull (Prod.fst : P × ℕ → P) measurable_fst).shift hτ (earlier_measurable m)
  have hc : Measurable (cost τ (earlier (P := P) m)) :=
    (measurable_of_countable (fun n : ℤ => (τ ^ n.natAbs)⁻¹)).comp (earlier_measurable m)
  refine Timed.blend (b := fun _ => 1) measurable_const hp ?_
  refine hx.reprice (measurable_const.mul hc) measurable_const (fun _ => one_pos)
    (inv_pos.mpr (pow_pos hτ.1 m)).le (fun p => ?_)
  change |1 * cost τ (earlier m) p| ≤ (τ^m)⁻¹ * 1
  rw [one_mul,mul_one]
  exact earlier_cost hτ m p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
