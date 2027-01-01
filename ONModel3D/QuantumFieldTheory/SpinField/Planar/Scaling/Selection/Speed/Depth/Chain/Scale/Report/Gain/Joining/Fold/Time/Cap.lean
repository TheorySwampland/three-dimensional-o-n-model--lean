module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Template
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! Each half of a cut retains only intervals that were already
present before the cut. This statement also holds for overlapping
chains when they occur in an auxiliary input to the operator. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere Hulled Tuning pad)
open Flow.Room (Before Below)
open Flow.Motor (Site' seam half)
open Real (exp log)
open QFTInfra.Foundation (Point radius)

variable {R L : ℝ} {x : Point 2} {w v : Family} {q : Sphere} {r : ℕ}

open Network.Flow (lowItem highItem innerPart outerPart highSet)
open scoped Classical

theorem low_before (F : Frame κ) (q : Sphere) (i : Item) :
    Before F.ratio.val (lowItem F.ratio.val q i) i := by
  rcases i with a|⟨z,t,n⟩
  · exact Before.refl _ _
  by_cases hz : z = q.1
  · simp only [lowItem,Sum.map_inr,ite_eq_left hz]
    refine ⟨rfl,le_rfl,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge ?_) t.property.le⟩
    have hn : Flow.below F.ratio.val t.val q.2.val n ≤ n+1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    change Flow.below F.ratio.val t.val q.2.val n - 1 ≤ n
    omega
  simp only [lowItem,Sum.map_inr,ite_eq_right hz]
  exact Before.refl _ _

theorem high_before (F : Frame κ) {i : Item}
    (hp : (q,i) ∈ highSet F.ratio.val) :
    Before F.ratio.val (highItem F.ratio.val F.ratio.property q i) i := by
  rcases i with a|⟨z,t,n⟩
  · exact Before.refl _ _
  by_cases hz : z = q.1
  · have hn : q.2.val < t.val * F.ratio.val^n := by
      change q.2.val < radius (z-q.1) + t.val * F.ratio.val^n at hp
      rwa [hz,Flow.Room.radial_zero,zero_add] at hp
    let m := Flow.within F.ratio.val t.val q.2.val n
    have hm : m ≤ n := by
      refine (Finset.card_le_card (t := Finset.range n) ?_).trans_eq (Finset.card_range n)
      intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      have hne : j ≠ n := by rintro rfl; exact hn.not_ge hj'
      exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hne)
    simp only [highItem,Sum.map_inr,ite_eq_left hz]
    refine ⟨rfl,le_mul_of_one_le_right t.property.le (one_le_pow₀ F.ratio_ge),?_⟩
    change t.val * F.ratio.val^m * F.ratio.val^(n-m) ≤ t.val * F.ratio.val^n
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  simp only [highItem,Sum.map_inr,ite_eq_right hz]
  exact Before.refl _ _

theorem inner_below (F : Frame κ) (w : Family) (q : Sphere) :
    Below F.ratio.val (innerPart F.ratio.val q w) w := by
  intro i
  obtain ⟨j,_,hj⟩ := Flow.Room.sieve_spec (T := Flow.lowSet) (p := q) (w := w)
    (lowItem F.ratio.val) i
  exact ⟨j,hj.symm ▸ low_before F q (w.2 j)⟩

theorem outer_below (F : Frame κ) (w : Family) (q : Sphere) :
    Below F.ratio.val (outerPart F.ratio.val F.ratio.property q w) w := by
  intro i
  obtain ⟨j,h,hj⟩ := Flow.Room.sieve_spec (T := highSet F.ratio.val) (p := q) (w := w)
    (highItem F.ratio.val F.ratio.property) i
  exact ⟨j,hj.symm ▸ high_before F h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The actual cutting sphere is itself a subinterval of the
selected chain. Neither half needs another exponent of growth. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere Hulled Tuning pad)
open Flow.Room (Before Below)
open Flow.Motor (Site' seam half)
open Real (exp log)
open QFTInfra.Foundation (Point radius)

variable {R L : ℝ} {x : Point 2} {w v : Family} {q : Sphere} {r : ℕ}

open Network.Flow (IsMark markSphere)
open Flow.Room (seed slot_index mark_at)

theorem seam_below (F : Frame κ) {n : ℕ} (hm : IsMark w n) :
    Below F.ratio.val (seed (markSphere F.ratio w n)) w := by
  obtain ⟨i,hi⟩ := slot_index hm
  obtain ⟨t,m,hx,hm',he⟩ := mark_at F.ratio hm
  intro j
  refine ⟨i,?_⟩
  rw [← hi,hx]
  refine ⟨rfl,?_,?_⟩
  · change t.val ≤ (markSphere F.ratio w n).2.val
    rw [he]
    exact le_mul_of_one_le_right t.property.le (one_le_pow₀ F.ratio_ge)
  change (markSphere F.ratio w n).2.val ≤ t.val * F.ratio.val^m
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge hm') t.property.le

theorem half_below (F : Frame κ) (b : Bool) {p : Site' r} (hm : IsMark p.1.1 p.2) :
    Below F.ratio.val (Flow.pad (half F b p).1 (half F b p).2) p.1.1 := by
  cases b with
  | true => exact (inner_below F p.1.1 (seam F p)).join (seam_below F hm)
  | false => exact (outer_below F p.1.1 (seam F p)).join (seam_below F hm)

theorem half_cost (F : Frame κ) (b : Bool) {p : Site' r} (hm : IsMark p.1.1 p.2) :
    extent F (half F b p) ≤ height F p.1.1 := height_mono (half_below F b hm)

theorem seam_fits (F : Frame κ) {p : Site' r} (hm : IsMark p.1.1 p.2) :
    Fits (height F p.1.1) (seam F p) :=
  (fits_pad F (half F true p).1 (half F true p).2).mono (half_cost F true hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! An interval with both ends in a specified range can be joined
to a second such interval at the same origin. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere Hulled Tuning pad)
open Flow.Room (Before Below)
open Flow.Motor (Site' seam half)
open Real (exp log)
open QFTInfra.Foundation (Point radius)

variable {R L : ℝ} {x : Point 2} {w v : Family} {q : Sphere} {r : ℕ}

def Enclosed (F : Frame κ) (R : ℝ) (x : Point 2) (w : Family) : Prop :=
  ∀ i, radius (x-(w.2 i).center) ≤ exp R ∧
    exp (-R) ≤ (w.2 i).first ∧ (w.2 i).last F.ratio.val ≤ exp R

theorem Enclosed.mono (h : Enclosed F R x w) (hl : R ≤ L) :
    Enclosed F L x w := by
  intro i
  obtain ⟨hd,hf,ht⟩ := h i
  have he := Real.exp_le_exp.mpr hl
  exact ⟨hd.trans he,(Real.exp_le_exp.mpr (neg_le_neg hl)).trans hf,ht.trans he⟩

theorem Enclosed.boxed (h : Enclosed F R x w) : Boxed R x w :=
  fun i => ⟨(h i).1,(h i).2.1,(Item.first_le F.ratio_ge _).trans (h i).2.2⟩

theorem Enclosed.join (hv : Enclosed F R x v) (hw : Enclosed F R x w) :
    Enclosed F R x (Flow.join v w) := by
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [Flow.join,Fin.append_left] using hv j
  | right j => simpa only [Flow.join,Fin.append_right] using hw j

theorem Enclosed.pad (h : Enclosed F R q.1 w) (hq : Fits R q) :
    Enclosed F R q.1 (Flow.pad w q) :=
  h.join (w := Flow.Room.seed q) fun _ =>
    ⟨(Flow.Room.radial_zero q.1).le.trans (Real.exp_pos _).le,hq.bounds⟩

theorem Enclosed.bound (h : Enclosed F R x w) (hR : 0 ≤ R) : height F w ≤ log 2 + R := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 from one_le_two)
  refine height_le (add_nonneg hl hR) ?_ (fun i =>
    (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left hl))).trans (h i).2.1)
  rw [Real.exp_add,Real.exp_log two_pos,two_mul]
  refine Flow.breadth_le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun i => (h i).2.2.trans (le_add_of_nonneg_right (Real.exp_pos _).le)) ?_
  intro i j
  have hd : radius ((w.2 i).center-x) ≤ exp R := by
    rw [← Volume.dist_center,dist_comm,Volume.dist_center]
    exact (h i).1
  exact (Flow.Room.triangle _ x _).trans (add_le_add hd (h j).1)

theorem enclosed_pad (F : Frame κ) (w : Family) (q : Sphere) :
    Enclosed F (height F (pad w q)) q.1 w := by
  intro i
  obtain ⟨j,hj⟩ := Flow.Room.old_pad w q F.ratio.val i
  exact ⟨deviation F w q i,(low F _ j).trans hj.first,
    hj.last.trans ((Flow.last_le_breadth _ _ j).trans (high F (pad w q)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Every template is fixed before taking the moving limit. Its
maximal position and common unit cost only an additive constant. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere Hulled Tuning pad)
open Flow.Room (Before Below)
open Flow.Motor (Site' seam half)
open Real (exp log)
open QFTInfra.Foundation (Point radius)

variable {R L : ℝ} {x : Point 2} {w v : Family} {q : Sphere} {r : ℕ}

open Flow.Motor (word capped tip hull opposite)
open Critical (Spacing)

def reach (v : Flow.Pattern) := 1 + ∑ i, radius (v.point i)

theorem reach_one (v : Flow.Pattern) : 1 ≤ reach v :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))

theorem point_le (v : Flow.Pattern) (i : Fin v.size) : radius (v.point i) ≤ reach v :=
  (Finset.single_le_sum (f := fun j => radius (v.point j)) (fun _ _ => Real.sqrt_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

def fixedCost (v : Flow.Pattern) (a : Spacing) := log (reach v) + |log a.val|

theorem fixedCost_nonneg (v : Flow.Pattern) (a : Spacing) : 0 ≤ fixedCost v a :=
  add_nonneg (Real.log_nonneg (reach_one v)) (abs_nonneg _)

theorem Fits.template (h : Fits R q) (F : Frame κ) (v : Flow.Pattern) (a : Spacing) :
    Enclosed F (fixedCost v a + R) q.1 (v.at a q) := by
  intro i
  have ha := ((h.resize a).mono (add_le_add
    (le_add_of_nonneg_left (Real.log_nonneg (reach_one v))) le_rfl :
    |log a.val| + R ≤ fixedCost v a + R)).bounds
  refine ⟨?_,ha⟩
  change radius (q.1 - (q.1 + q.2.val • v.point i)) ≤ _
  rw [← sub_sub,sub_self,zero_sub,Stress.Geometry.radius_neg,
    Stress.Geometry.radius_smul q.2.property.le,Real.exp_add]
  have hl : log (reach v) ≤ fixedCost v a := le_add_of_nonneg_right (abs_nonneg _)
  have hr := (Real.log_le_iff_le_exp (zero_lt_one.trans_le (reach_one v))).mp hl
  rw [mul_comm q.2.val]
  exact mul_le_mul ((point_le v i).trans hr) h.bounds.2 q.2.property.le (Real.exp_pos _).le

variable {p : Hulled} {N : Tuning κ}

def capCost (F : Frame κ) (N : Tuning κ) (b : Bool) (i : Fin F.ends.count) :=
  fixedCost (word F b i) F.ends.unit + |log (F.tone N.margin).val|

theorem capCost_nonneg (F : Frame κ) (N : Tuning κ) (b : Bool) (i : Fin F.ends.count) :
    0 ≤ capCost F N b i :=
  add_nonneg (fixedCost_nonneg _ _) (abs_nonneg _)

theorem cap_fits (F : Frame κ) (N : Tuning κ) (b : Bool) (i : Fin F.ends.count) (p : Hulled) :
    Fits (capCost F N b i + extent F p) (hull F N p.2) :=
  ((fits_pad F p.1 p.2).resize (F.tone N.margin)).mono
    (add_le_add (le_add_of_nonneg_left (fixedCost_nonneg _ _)) le_rfl)

theorem cap_box (F : Frame κ) (N : Tuning κ) (b : Bool) (i : Fin F.ends.count) (p : Hulled) :
    Enclosed F (capCost F N b i + extent F p) p.2.1 (capped F b i p) :=
  ((enclosed_pad F p.1 p.2).mono (le_add_of_nonneg_left (capCost_nonneg F N b i))).join
    (((fits_pad F p.1 p.2).template F (word F b i) F.ends.unit).mono
      (add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl))

theorem hull_bound (F : Frame κ) (N : Tuning κ) (b : Bool) (i : Fin F.ends.count) (p : Hulled) :
    extent F (capped F b i p,hull F N p.2) ≤ log 2 + capCost F N b i + extent F p := by
  have ha := cap_fits F N b i p
  have hw : Enclosed F (capCost F N b i + extent F p) (hull F N p.2).1 (capped F b i p) :=
    cap_box F N b i p
  exact ((hw.pad ha).bound ha.nonneg).trans_eq (add_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
