module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Approximation

/-! Letter tests, the actual laws and the clipping bound on the
posterior orbit space. Only the observation at time zero is used to
realize each moving letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open MeasureTheory Reference Finset
open scoped Topology

variable {A : Type} [Fintype A] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {B : Tests A E}

def Tests.map (B : Tests A E) (L : E →ₗ[ℝ] H) : Tests A H where
  one := L B.one
  word S w := L (B.word S w)
  split S T h w := by rw [B.split S T h w,map_sum]

theorem Tests.map_expand (L : E →ₗ[ℝ] H) (S : Finset Site) (a : (↥S → A) → ℝ) :
    (B.map L).expand S a = L (B.expand S a) := by
  simp only [Tests.expand,Tests.map,map_sum,map_smul]

namespace Prediction

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q p : Letters A}
    {Q : Sample B q} (P : Prediction Q H)

def tests : Tests A P.Test := B.map P.lift.toLinearMap

theorem average_one : P.average P.tests.one = 1 := Q.law_one

theorem average_word (S : Finset Site) (w : ↥S → A) :
    P.average (P.tests.word S w) = entries q S w := Q.law_word S w

theorem invariant : P.posterior P.average = P.average := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := P.surjective x
  rw [P.posterior_lift,P.average_lift,P.average_lift,P.mean]

theorem read_expand (S : Finset Site) (a : (↥S → A) → ℝ) :
    P.read (P.tests.expand S a) = (B.map P.view).expand S a := by
  rw [tests,Tests.map_expand,Tests.map_expand]
  exact P.read_lift _

variable (R : Sample (B.map P.view) p)

/-- A moving law on the weak observation space determines an
actual law on orbit tests, without any new positivity assumption. -/
def sample : Sample P.tests p where
  embed := R.embed.comp P.read
  one := by
    change R.embed (P.read (P.lift B.one)) = _
    rw [P.read_lift]
    exact R.one
  word S w := by
    change R.embed (P.read (P.lift (B.word S w))) = _
    rw [P.read_lift]
    exact R.word _ _
  positive := R.positive

theorem law_lift (f : E) :
    (P.sample R).law (P.lift f) = R.law (P.view f) := by
  change R.law (P.read (P.lift f)) = _
  rw [P.read_lift]

theorem sample_norm : ‖(P.sample R).embed‖ ≤ ‖R.embed‖ * ‖P.read‖ :=
  R.embed.opNorm_comp_le P.read

/-- Transfer only the approximation on the spatial output norm.
The original test need not obey a one-step contraction there. -/
theorem approximation {L : Exhaustion} {w : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : R.Approximation L w C) :
    (P.sample R).Approximation L w (C * ‖P.read‖) := by
  intro f N
  obtain ⟨a,h⟩ := ha (P.read f) N
  refine ⟨a,le_trans (le_of_eq ?_) (h.trans ?_)⟩
  · apply sum_congr rfl
    intro n _
    change w n * ‖R.embed (P.read (f - P.tests.expand (L.box n) (a n)))‖ = _
    rw [map_sub,P.read_expand]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.read.le_opNorm f) hC

theorem control (p' : Letters A) {L : Exhaustion} {w : ℕ → ℝ} {C : ℝ}
    (hw : ∀ n, 1 ≤ w n) (hC : 0 ≤ C) (ha : R.Approximation L w C) :
    ((P.sample R).tower p' L).Control w (C * ‖P.read‖) :=
  (P.sample R).control p' hw (mul_nonneg hC (norm_nonneg P.read)) (P.approximation R hC ha)

end Prediction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
