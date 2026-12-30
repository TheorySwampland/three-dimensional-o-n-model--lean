module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Parameter
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The overlap with the last arc increases throughout the sweep.
Its exterior increment is on the other side of the fixed chord
circle and moves in the reverse order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Real Set Metric

variable {p u v x y : ℝ} {z : ℂ}

def domain (p : ℝ) := ball (0:ℂ) (4*p)
def cap (p u : ℝ) := domain p ∩ {z | 0 < value p u z}

theorem continuous_value (p u : ℝ) : Continuous (value p u) := by unfold value; fun_prop
theorem domain_open (p : ℝ) : IsOpen (domain p) := isOpen_ball
theorem domain_bounded (p : ℝ) : Bornology.IsBounded (domain p) := isBounded_ball

theorem cap_open (p u : ℝ) : IsOpen (cap p u) :=
  (domain_open p).inter (isOpen_lt continuous_const (continuous_value p u))

theorem domain_norm (hz : z ∈ domain p) : ‖z‖ < 4*p := mem_ball_zero_iff.mp hz

theorem left_angle : (-12:ℝ) ∈ angles := ⟨le_rfl,by norm_num⟩
theorem right_angle : (12:ℝ) ∈ angles := ⟨by norm_num,le_rfl⟩

theorem near_mono (hp : p ∈ small) (hu : u ∈ angles) (hv : v ∈ angles)
    (he : u ≤ v) (hz : ‖z‖ ≤ p) : value p u z ≤ value p v z :=
  sub_le_sub (mul_le_mul_of_nonneg_right (slope_mono hp hu hv he)
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2))) le_rfl

theorem far_mono (hp : p ∈ small) (hu : u ∈ angles) (hv : v ∈ angles)
    (he : u ≤ v) (hz : p ≤ ‖z‖) : value p v z ≤ value p u z :=
  sub_le_sub (mul_le_mul_of_nonpos_right (slope_mono hp hu hv he)
    (sub_nonpos.mpr (pow_le_pow_left₀ hp.1.le hz 2))) le_rfl

theorem covered (hp : p ∈ small) (hu : u ∈ angles) :
    cap p u ⊆ cap p (-12) ∪ cap p 12 := by
  rintro z ⟨hz,h⟩
  rcases le_total ‖z‖ p with h'|h'
  · exact .inr ⟨hz,lt_of_lt_of_le h (near_mono hp hu right_angle hu.2 h')⟩
  exact .inl ⟨hz,lt_of_lt_of_le h (far_mono hp left_angle hu hu.1 h')⟩

theorem common_mono (hp : p ∈ small) :
    MonotoneOn (fun u => cap p u ∩ cap p 12) angles := by
  rintro u hu v hv he z ⟨⟨hz,h⟩,h'⟩
  refine ⟨⟨hz,?_⟩,h'⟩
  rcases le_total ‖z‖ p with hlo|hhi
  · exact lt_of_lt_of_le h (near_mono hp hu hv he hlo)
  exact lt_of_lt_of_le h'.2 (far_mono hp hv right_angle hv.2 hhi)

theorem advance (hp : p ∈ small) (hu : u ∈ angles) (hv : v ∈ angles)
    (he : u < v) (hz : ‖z‖ ≤ p/4) (h : -(v-u)*p^2/8 ≤ value p u z) :
    z ∈ cap p v ∩ cap p 12 := by
  have hb : p^2/2 ≤ p^2-‖z‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2,sq_nonneg p]
  have ha := mul_le_mul (increase hp hu hv he.le) hb
    (by positivity : 0 ≤ p^2/2) (sub_nonneg.mpr (slope_mono hp hu hv he.le))
  have ho := sub_pos.mpr he
  have hh : 0 < (v-u)*p^2 := mul_pos ho (pow_pos hp.1 2)
  have hi : 0 < value p v z := by
    unfold value at h ⊢
    linarith only [h,ha,hh]
  have ht : z ∈ domain p := mem_ball_zero_iff.mpr (by linarith only [hp.1,hz])
  exact ⟨⟨ht,hi⟩,ht,hi.trans_le (near_mono hp hv right_angle hv.2 (by linarith only [hp.1,hz]))⟩

theorem cap_disjoint {Y : Set ℂ} (h : ∀ z ∈ Y, value p u z ≤ 0) :
    Disjoint (cap p u) Y :=
  Set.disjoint_left.mpr fun z hz hy => (show 0 < value p u z from hz.2).not_ge (h z hy)

theorem closure_domain (hz : z ∈ closure (domain p)) : ‖z‖ ≤ 4*p :=
  mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
