module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Result
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The two strict sides of a patch and a circular cut on either side of the common floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

def side (e : Bool) (p : Patch) := if e then p.below else p.above

def half (e : Bool) (s : Support) := if e then s.lower else s.reverse.lower

def clip (e : Bool) (f : Frame) (b r : ℝ) : Support :=
  ⟨f.pole (b + sign e 30),b + sign e (30-r)⟩

def core (e : Bool) (p : Patch) (s : Support) := side e p ∩ half e s

def free (e : Bool) (p : Patch) (s : Support) := side (!e) p ∪ half (!e) s

def slit (p : Patch) (f : Frame) (b r : ℝ) :=
  free true p (clip true f b r) ∩ free false p (clip false f b r)

theorem mem_slit : y ∈ slit p f b r ↔
    y ∈ free e p (clip e f b r) ∧ y ∈ free (!e) p (clip (!e) f b r) := by
  cases e
  · exact and_comm
  rfl

theorem sign_not (e : Bool) (x : ℝ) : sign (!e) x = -sign e x := by
  cases e <;> simp [sign]

theorem half_score : y ∈ half e s ↔ 0 < sign e (s.score y) := by
  cases e <;> simp [half,sign,Support.lower,Support.score_reverse]

theorem half_clip (hy : ‖y‖ = 1) :
    y ∈ half e (clip e f b r) ↔ r-15*‖y-f.base‖^2 < sign e (f.score b y) := by
  rw [half_score,clip,Support.score,Frame.score,Frame.pole,Frame.pole,
    inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  cases e <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> intro hi <;> linarith only [hi,chord f.norm_base hy]

theorem half_free (hy : ‖y‖ = 1) :
    y ∈ half (!e) (clip e f b r) ↔ sign e (f.score b y) < r-15*‖y-f.base‖^2 := by
  rw [half_score,sign_not,clip,Support.score,Frame.score,Frame.pole,Frame.pole,
    inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  cases e <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> intro hi <;> linarith only [hi,chord f.norm_base hy]

theorem clip_upright (g : Data f k a b h L) (hr : |r| ≤ 1) (e : Bool) :
    (clip e f b r).Upright := by
  constructor
  · simp only [clip,Frame.pole,PiLp.add_apply,PiLp.smul_apply,g.normal,g.base,north,
      triple_one,smul_eq_mul]
    norm_num
  simp only [clip,Frame.pole,PiLp.add_apply,PiLp.smul_apply,g.normal,g.base,north,
    triple_zero,smul_eq_mul]
  cases e <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> apply abs_le.mpr <;>
    constructor <;> linarith only [(abs_le.mp g.floor.2).1,(abs_le.mp g.floor.2).2,
      (abs_le.mp hr).1,(abs_le.mp hr).2]

theorem side_open (e : Bool) (p : Patch) : IsOpen (side e p) := by
  cases e
  · exact p.above_open
  exact p.below_open

theorem half_open (e : Bool) (s : Support) : IsOpen (half e s) := by
  cases e
  · exact s.reverse.opened
  exact s.opened

theorem core_open (e : Bool) (p : Patch) (s : Support) : IsOpen (core e p s) :=
  (side_open _ _).inter (half_open _ _)

theorem free_open (e : Bool) (p : Patch) (s : Support) : IsOpen (free e p s) :=
  (side_open _ _).union (half_open _ _)

theorem slit_open (p : Patch) (f : Frame) (b r : ℝ) : IsOpen (slit p f b r) :=
  (free_open _ _ _).inter (free_open _ _ _)

theorem sides (e : Bool) (p : Patch) : Disjoint (side e p) (side (!e) p) := by
  cases e
  · exact p.disjoint.symm
  exact p.disjoint

theorem apart (e : Bool) (p : Patch) (s : Support) :
    Disjoint (core e p s) (free e p s) := by
  refine disjoint_left.mpr fun y hy hz => ?_
  rcases hz with hz|hz
  · exact disjoint_left.mp (sides e p) hy.1 hz
  rw [half_score,sign_not] at hz
  exact (neg_pos.mp hz).not_ge (half_score.mp hy.2).le

theorem away (e : Bool) (p : Patch) (f : Frame) (b r : ℝ) :
    Disjoint (core e p (clip e f b r)) (slit p f b r) :=
  (apart e _ _).mono_right fun _ hy => (mem_slit.mp hy).1

theorem side_local (g : Data f k a b h L) (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 2*L) :
    y ∈ side e (patch f k a b L) ↔ 0 < sign e (profile f k a b y) := by
  cases e
  · rw [show sign false (profile f k a b y) = -profile f k a b y from rfl,neg_pos]
    exact g.local_above hy hd
  exact g.local_below hy hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
