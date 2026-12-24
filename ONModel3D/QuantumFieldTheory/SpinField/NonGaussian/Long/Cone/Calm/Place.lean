module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.AxisMean
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Tide
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Coarse

/-! The good sites of a ball at one dyadic scale. Both the two neighbours on the axis and the ring
keep half of their mass, so a pad keeps a quarter of the axial unit and the ring keeps half of its
least mass. The windows of the sites of the ball lie in the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Arrival place)
open Relative (Pristine points in_set)
open Relative.Probe (frame frame_outside frame_mem lifted_points)
open Bridge.Prediction (mem_observedSites region region_mono mem_region)
open Critical (mem_box_norm)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ : ℝ} {S : Arrival} {v j : ℕ}

/-- The region of radius twice the ring scale around a site of the ball lies in the frame. -/
theorem ball_region (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : ↥S.box} (hx : x ∈ ball S v ρ) :
    region x.val (2*2^j) ⊆ frame S.o v := by
  intro z hz
  rw [frame_mem]
  intro k
  have hp : (0:ℝ) < 2^v := by positivity
  have h₁ : |((x.val k - S.o k : ℤ):ℝ)| ≤ ρ*2^v := by
    have h := (PiLp.norm_apply_le (place v S.o x.val) k).trans (mem_ball.mp hx)
    have he : place v S.o x.val k = ((x.val k - S.o k : ℤ):ℝ)/(2:ℝ)^v := by
      rw [Arrival.place_flat]
      rfl
    rwa [he,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
  have h₂ : |((z k - x.val k : ℤ):ℝ)| ≤ 2*(2:ℝ)^j := by
    have := (norm_le_pi_norm (z - x.val) k).trans (mem_box_norm.mp (mem_region.mp hz))
    rw [Pi.sub_apply,Int.norm_eq_abs] at this
    exact this.trans_eq (by push_cast; ring)
  have h₃ : |((z k - S.o k : ℤ):ℝ)| < 16*2^v := by
    have : ((z k - S.o k : ℤ):ℝ) = ((z k - x.val k : ℤ):ℝ) + ((x.val k - S.o k : ℤ):ℝ) := by push_cast; ring
    rw [this]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [h₁,h₂,hin]
  have h₄ := abs_lt.mp h₃
  constructor
  · exact_mod_cast h₄.1.le
  · exact_mod_cast h₄.2

theorem near_frame (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : ↥S.box} (hx : x ∈ ball S v ρ) {z : Site}
    (hz : ‖z - x.val‖ ≤ 2*(2:ℝ)^j) : z ∈ frame S.o v :=
  ball_region hin hx (mem_region.mpr (mem_box_norm.mpr (hz.trans_eq (by push_cast; ring))))

theorem ring_panel (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : ↥S.box} (hx : x ∈ ball S v ρ) :
    ring S.box j x ⊆ S.panel v := fun _ hz =>
  (mem_observedSites ..).mpr (near_frame hin hx (mem_ring.mp hz).2)

theorem axis_frame (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : ↥S.box} (hx : x ∈ ball S v ρ) :
    x.val + axisStep j ∈ frame S.o v ∧ x.val - axisStep j ∈ frame S.o v := by
  have hp : (0:ℝ) < 2^j := by positivity
  refine ⟨near_frame hin hx ?_,near_frame hin hx ?_⟩
  · rw [add_sub_cancel_left,axisStep_norm]; linarith
  · rw [sub_sub_cancel_left,norm_neg,axisStep_norm]; linarith

theorem frame_box (h : S.Ready M v) (hM : 16 ≤ M) : frame S.o v ⊆ S.box :=
  (frame_outside S.o v).trans ((region_mono _ (Nat.mul_le_mul_right _ hM)).trans h.intact.inside)

/-- The sites whose axis window and ring both keep half of their mass at the scale 2^j. -/
def sound (S : Arrival) (j : ℕ) (r : ↥S.box → ℝ) : Set ↥S.box :=
  good S.graph (axisWindow S.box j) S.q r ∩ good S.graph (ring S.box j) S.q r

theorem sound_seen (S : Arrival) (j : ℕ) : Seen (sound S j) := fun y =>
  (good_seen S.graph _ S.q y).inter (good_seen S.graph _ S.q y)

theorem sound_compl {r : ↥S.box → ℝ} {y : ↥S.box} (hy : ‖place v S.o y.val‖ ≤ ρ) (h : y ∉ sound S j r) :
    y ∈ coarse S v (axisWindow S.box j) ρ r ∪ coarse S v (ring S.box j) ρ r := by
  by_contra hn
  simp only [Set.mem_union,not_or] at hn
  refine h ⟨?_,?_⟩
  · by_contra hc
    exact hn.1 ⟨hy,by rw [← bad_compl]; exact hc⟩
  · by_contra hc
    exact hn.2 ⟨hy,by rw [← bad_compl]; exact hc⟩

open scoped Classical in
/-- A set of sound sites of the ball has good pads and good rings. -/
theorem sound_pads (hν : IsFreeBoundaryState betaChi ν) (h : S.Ready M v) (hM : 16 ≤ M) (hρ : ρ < 16)
    (hpr : Pristine ν S.q (S.panel v)) (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {P : Set ↥S.box} {r : ↥S.box → ℝ}
    (hP : ∀ x ∈ P, x ∈ ball S v ρ ∧ x ∈ sound S j r) :
    GoodPads ν r h.intact.origin (Finset.univ.filter (· ∈ P)) (axisPad ν r h.intact.origin j) j ∧
      (∀ x ∈ P, ringFloor ν j ≤ around S.graph (ring S.box j) r x) ∧ ∀ x ∈ P, x ∈ ball S v ρ := by
  have hpts : points (S.panel v) = frame S.o v := lifted_points (frame_box h hM)
  refine ⟨goodPads_of_good hν h.intact.origin hpr fun x hx => ?_,fun x hx => ?_,fun x hx => (hP x hx).1⟩
  · obtain ⟨hb,hs⟩ := hP x (Finset.mem_filter.mp hx).2
    rw [hpts]
    exact ⟨ball_panel hρ S v hb,(axis_frame hin hb).1,(axis_frame hin hb).2,hs.1⟩
  · obtain ⟨hb,hs⟩ := hP x hx
    have h₁ := ring_mass hν hpr (ball_panel hρ S v hb) (ring_panel hin hb)
      ((ball_region hin hb).trans (frame_box h hM))
    have h₂ : around S.graph (ring S.box j) S.q x ≤ 2 * around S.graph (ring S.box j) r x := hs.2
    unfold ringFloor
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
