module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source.Ring
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Axis

/-! Two ordinary labels are placed concentrically at each node, one in a
small ball and the other in the surrounding annulus. Their supports are disjoint
and each gives the same exterior potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Chain (newton)
open Colour (Window)
open scoped Classical ENNReal Topology


variable {D b : ℕ} {p y : Space}

/-- Scale of the two sources at depth `b`. -/
def radius (b : ℕ) : ℝ := side b / 16

theorem radius_pos (b : ℕ) : 0 < radius b := div_pos (side_pos _) (by norm_num)

theorem radius_lt (b : ℕ) : 6 * radius b < side b := by
  unfold radius
  linarith [side_pos b]

theorem side_one (b : ℕ) : side b ≤ 1 := by
  simpa [side] using Colour.side_anti (Nat.zero_le b)

def radial (b : ℕ) (a : Bool) : Space → ℝ :=
  if a then Hit.density (radius b) else ring (radius b)

def place (b : ℕ) (a : Bool) (p : Space) (x : Space) : ℝ := radial b a (x - p)

theorem continuous_place (b : ℕ) (a : Bool) (p : Space) : Continuous (place b a p) := by
  have h : Continuous (radial b a) := by
    unfold radial
    split_ifs
    exacts [(Hit.contDiff_density _).continuous, continuous_ring _]
  exact h.comp (continuous_id.sub continuous_const)

theorem place_turn (b : ℕ) (a : Bool) (p y : Space) :
    place b a (turn p) (turn y) = place b a p y := by
  cases a <;> simp [place, radial, Hit.density, ring, Chain.cap, Kernel.turn_sub]

theorem exterior (a : Bool) (h : 6 * radius b < ‖y - p‖) :
    newton (place b a p) y = ‖y - p‖⁻¹ := by
  unfold place
  rw [Hit.newton_translate]
  cases a with
  | false => exact newton_ring (radius_pos _) h
  | true =>
    exact Hit.newton_density (radius_pos b) (by linarith [radius_pos b] : 3 / 2 * radius b < ‖y - p‖)

theorem ball_support (h : y ∈ tsupport (place b true p)) : ‖y - p‖ ≤ 3 / 2 * radius b := by
  have hs : tsupport (place b true p) ⊆ {z | ‖z - p‖ ≤ 3 / 2 * radius b} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le (by fun_prop) continuous_const)
    exact le_of_not_gt fun hn => hz (Hit.density_zero (radius_pos b) hn.le)
  exact hs h

theorem ring_support (h : y ∈ tsupport (place b false p)) :
    2 * radius b ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ 6 * radius b := by
  have hs : tsupport (place b false p) ⊆ {z | 2 * radius b ≤ ‖z - p‖ ∧ ‖z - p‖ ≤ 6 * radius b} := by
    have hc : Continuous (fun z : Space => ‖z - p‖) := by fun_prop
    refine closure_minimal (fun z hz => ?_) ((isClosed_le continuous_const hc).inter
      (isClosed_le hc continuous_const))
    exact ⟨le_of_not_gt fun hn => hz (ring_zero_inside (radius_pos b) hn.le),
      le_of_not_gt fun hn => hz (ring_zero_outside (radius_pos b) hn.le)⟩
  exact hs h

theorem support {a : Bool} (h : y ∈ tsupport (place b a p)) : ‖y - p‖ ≤ 6 * radius b := by
  cases a
  · exact (ring_support h).2
  · linarith [ball_support h, radius_pos b]

theorem disjoint (b : ℕ) (p : Space) : Disjoint (tsupport (place b true p)) (tsupport (place b false p)) :=
  Set.disjoint_left.mpr fun _ h h' => by linarith [ball_support h, (ring_support h').1, radius_pos b]

theorem window (b : ℕ) (a : Bool) (hp : ‖p‖ ≤ 3 * D) : Window D (place b a p) := by
  have hs : tsupport (place b a p) ⊆ Metric.ball (0 : Space) ((4 * D + 1 : ℕ) : ℝ) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    push_cast
    linarith [norm_sub_norm_le z p, support hz, radius_lt b, side_one b]
  exact ⟨continuous_place _ _ _, (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans Metric.ball_subset_closedBall), hs⟩

theorem turn_norm (p : Space) : ‖turn p‖ = ‖p‖ := by
  have h0 : turn 0 = 0 := by ext; simp [turn]
  simpa only [h0, sub_zero] using Kernel.turn_sub p 0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source
end
