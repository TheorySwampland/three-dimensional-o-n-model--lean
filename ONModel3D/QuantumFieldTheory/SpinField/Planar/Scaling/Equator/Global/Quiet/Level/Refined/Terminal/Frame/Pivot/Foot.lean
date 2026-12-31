module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Chip

/-! A reference circle with a quadratic cut contains both departures of the local floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

open Tent (outer arm)
open Strong.Hinge (arc)

def foot (e : Bool) (f : Frame) (b : ℝ) := stereo ⁻¹' half e (Support.based f b)
def breadth (L : ℝ) := 10^6*L^2
def hole (e : Bool) (f : Frame) (b L : ℝ) :=
  (stereo ⁻¹' half (!e) (clip e f b (breadth L))) ∩ ball 0 outer

theorem foot_open (e : Bool) (f : Frame) (b : ℝ) : IsOpen (foot e f b) :=
  (half_open _ _).preimage stereo_continuous

theorem hole_open (e : Bool) (f : Frame) (b L : ℝ) : IsOpen (hole e f b L) :=
  ((half_open _ _).preimage stereo_continuous).inter isOpen_ball

theorem mem_foot : z ∈ foot e f b ↔ 0 < sign e (f.score b (stereo z)) := half_score

theorem foot_upright (g : Data f k a b h L) : (Support.based f b).Upright :=
  g.upright.floor

theorem breadth_small (g : Data f k a b h L) : |breadth L| ≤ 1 := by
  unfold breadth
  rw [abs_of_nonneg (by positivity)]
  linarith only [pow_le_pow_left₀ g.size.1.le g.size.2 2]

theorem feet (e : Bool) (f : Frame) (b : ℝ) :
    Disjoint (foot e f b) (foot (!e) f b) := (half_apart _ _).preimage _

theorem foot_closure (hu : s.Upright) (hz : ‖z‖ ≤ 1/10000)
    (hn : stereo z ∉ half (!e) s) : z ∈ closure (stereo ⁻¹' half e s) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min (ε/2) (1/10000)
  have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
  have hi := half_rise hu hz (show t ∈ Ioc (0:ℝ) (1/10000) from ⟨ht,min_le_right _ _⟩) hn
  rw [Bool.not_not] at hi
  refine ⟨_,hi,?_⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,direction_norm,
    Real.norm_of_nonneg ht.le,mul_one]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

theorem arc_room (g : Data f k a b h L) {t : ℝ} (ht : t ≤ arm) :
    f.disk t ⊆ ball 0 (outer/4) := by
  intro z hz
  have hi : ‖stereo z-north‖ < arm := by
    rw [← g.base]
    exact lt_of_lt_of_le hz ht
  have hu := Strong.Hinge.axial_bound f (l := arm) (z := z) (by norm_num [arm,outer]) hi
  exact mem_ball_zero_iff.mpr (hu.trans (by norm_num [arm,outer]))

theorem inside_hole (g : Data f k a b h L) (hz : z ∈ foot e f b ∩ hole e f b L) :
    ‖stereo z-f.base‖ < 1000*L ∧ sign e (f.score b (stereo z)) ≤ Tent.width L := by
  have hi := mem_foot.mp hz.1
  have hj := (half_free (stereo_unit z)).mp hz.2.1
  unfold breadth at hj
  constructor
  · apply (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) g.size.1.le)).mp
    linarith only [hi,hj,sq_pos_of_pos g.size.1]
  unfold Tent.width
  linarith only [hj,sq_nonneg ‖stereo z-f.base‖,sq_nonneg L]

theorem foot_inside (g : Data f k a b h L) (e : Bool) :
    foot e f b ∩ hole e f b L ⊆ ball 0 (outer/4) := by
  intro z hz
  exact arc_room g (show 1000*L ≤ arm by unfold arm outer; linarith only [g.size.2])
    (inside_hole g hz).1

theorem foot_room (g : Data f k a b h L) (e : Bool) :
    ((foot e f b ∩ ball 0 outer) \ closure (hole e f b L)).Nonempty := by
  have hn : stereo 0 ∉ half (!e) (Support.based f b) := by
    change (0:ℂ) ∉ foot (!e) f b
    rw [mem_foot,show stereo 0 = f.base from (axis_base 0).symm.trans g.base.symm,
      f.score_chord _ f.norm_base,sub_self,norm_zero,f.nb]
    cases e <;> norm_num [sign]
  have ht : outer/2 ∈ Ioc (0:ℝ) (1/10000) := by constructor <;> norm_num [outer]
  have hi := half_rise (foot_upright g) (by norm_num : ‖(0:ℂ)‖ ≤ 1/10000) ht hn
  rw [Bool.not_not] at hi
  let z := (0:ℂ)+(outer/2) • direction (!e)
  have hn' : ‖z‖ = outer/2 := by
    rw [show z = (outer/2) • direction (!e) from zero_add _,norm_smul,direction_norm,
      Real.norm_of_nonneg ht.1.le,mul_one]
  have hu := (foot_open e f b).inter
    (isOpen_lt (show Continuous fun _ : ℂ => outer/4 from continuous_const) continuous_norm)
  have hd : Disjoint (foot e f b ∩ {w : ℂ | outer/4 < ‖w‖}) (hole e f b L) :=
    disjoint_left.mpr fun w h₁ h₂ =>
      (mem_ball_zero_iff.mp (foot_inside g e ⟨h₁.1,h₂⟩)).not_ge (le_of_lt h₁.2)
  exact ⟨z,⟨hi,mem_ball_zero_iff.mpr (by rw [hn']; norm_num [outer])⟩,
    disjoint_left.mp (off_closure hu hd) ⟨hi,show outer/4 < ‖z‖ by rw [hn']; norm_num [outer]⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
