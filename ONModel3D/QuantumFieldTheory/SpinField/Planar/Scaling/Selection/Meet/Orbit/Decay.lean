module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Visibility
import Mathlib.Tactic.Positivity

/-! An estimate on finite words and finite output layers constructs
the actual test space for the stationary block channel. The input
and output spatial weights can differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit

open Reference Filter Finset
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {v w : ℕ → ℝ} {C r : ℝ}

def centered (hk : K.push q = q) (t : ℕ) (f : Hilbert q) :=
  (step hk ^ t) f - (source hk).law f • (Hilbert.tests q).one

theorem rough (hk : K.push q = q) (t : ℕ) (f : Hilbert q) :
    ‖centered hk t f‖ ≤ (1 + ‖(Hilbert.tests q).one‖) * ‖f‖ := by
  rw [centered,add_mul,one_mul,mul_comm ‖(Hilbert.tests q).one‖]
  refine (norm_sub_le _ _).trans (add_le_add (iterate_norm hk t f) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Hilbert.law_bound q (Reverse.positive hk) f) (norm_nonneg _)

/-- All tests in this estimate are finite: one input box and a
finite sum of projections of the output. -/
def Decay (hk : K.push q = q) (w v : ℕ → ℝ) (r C : ℝ) : Prop :=
  ∀ (t n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) (N : ℕ),
    let f := (Hilbert.tests q).expand (cubes.box n) a
    ∑ j ∈ range N, (source hk).amount cubes v (centered hk t f) j ≤
      (r^t*C) * (w n * ‖f‖)

namespace Spatial

variable (h : Spatial hk w) (k : Spatial hk v)

def movement (t : ℕ) : h.Space →ₗ[ℝ] k.Space :=
  (h.view k).comp (h.iterate^t - h.sample.law.toLinearMap.smulRight h.tests.one)

theorem movement_embed (t : ℕ) (f : h.Space) :
    k.embed (h.movement k t f) = centered hk t (h.embed f) := by
  change k.embed (h.view k ((h.iterate^t) f - h.sample.law f • h.tests.one)) = _
  rw [h.forget,map_sub,h.embed_pow,map_smul,h.one]
  rfl

theorem decay (hr : 0 < r) (hC : 0 ≤ C) (hd : Decay hk w v r C) (f : h.Space) (t : ℕ) :
    ‖h.view k ((h.iterate^t) f - h.sample.law f • h.tests.one)‖ ≤ r^t * (C*‖f‖) := by
  rw [← mul_assoc]
  refine h.layer.extend k.layer (T := h.movement k t)
    (c := 1 + ‖(Hilbert.tests q).one‖) (by positivity) ?_ ?_ f
  · intro g
    change ‖k.embed (h.movement k t g)‖ ≤ _
    rw [h.movement_embed]
    exact rough hk _ _
  intro n a
  have hu := (k.layer.sum (h.movement k t (h.tests.expand (cubes.box n) a))).tendsto_sum_nat
  refine le_of_tendsto hu (Eventually.of_forall fun N => ?_)
  rw [k.amount,h.movement_embed,h.expand]
  change _ ≤ _ * (w n * ‖h.embed (h.tests.expand (cubes.box n) a)‖)
  rw [h.expand]
  exact hd t n a N

/-- Construct the prediction used by the zero-mass contraction
directly from the block channel and the two spatial estimates. -/
def prediction (hr : 0 < r) (hu : r < 1) (hC : 0 ≤ C) (hd : Decay hk w v r C) :
    Prediction h.sample k.Space where
  step := h.iterate
  one := h.embed_injective (by rw [h.iterate_embed,h.one,constant])
  mean f := by
    change (source hk).law (h.embed (h.iterate f)) = _
    rw [h.iterate_embed,Orbit.mean]
    rfl
  view := h.view k
  r := r
  pos := hr
  lt := hu
  C := C
  nonneg := hC
  decay := h.decay k hr hC hd

theorem posterior_step (hr : 0 < r) (hu : r < 1) (hC : 0 ≤ C) (hd : Decay hk w v r C)
    (f : h.Space) :
    let P := h.prediction k hr hu hC hd
    k.embed (P.read (P.predict (P.lift f))) = step hk (h.embed f) := by
  intro P
  rw [P.predict_lift,P.read_lift]
  exact (h.forget k (h.iterate f)).trans (h.iterate_embed f)

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit
