module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Advance

/-! Plane signals of a shrinking positive kernel. A dyadic reference
time together with the one-point heat evolution determines the actual
vector at every later distance, including lattice rounding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample heat_le)
open Detection.Positive.Cross (Frame Space wave below)
open Detection.Mixing (Advances transition transition_pow transition_bound)

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber} {χ : P.Charge}
    {C D : Frame P l} {K : Family N Detection.Positive.Axial.width}
    {d a b : ℝ} {x y : P.E}

def planeSignal (d : ℝ) (K : Family N Detection.Positive.Axial.width) (p : ι → ℕ)
    (z : ℕ × ι) : Space :=
  Detection.Positive.Axial.width z.1 ^ (-d) • wave (p z.2) (sample K z.1 z.2)

def PlaneLimit (C : Frame P l) (d : ℝ) (K : Family N Detection.Positive.Axial.width)
    (a : ℝ) (x : P.E) : Prop :=
  ∀ p : ι → ℕ, Tendsto (fun i => (p i : ℝ) / N i) l (𝓝 a) →
    Tendsto (fun z : ℕ × ι => dist (planeSignal d K p z) (C.lift z.2 x)) (atTop.curry l) (𝓝 0)

theorem radius_limit (hn : Tendsto N l atTop) (ha : 0 < a) :
    Tendsto (fun i => (⌊a * N i⌋₊:ℝ) / N i) l (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha.le).comp (tendsto_natCast_atTop_atTop.comp hn)

theorem time_order (hn : Tendsto N l atTop)
    (hp : Tendsto (fun i => (p i:ℝ) / N i) l (𝓝 a))
    (hq : Tendsto (fun i => (q i:ℝ) / N i) l (𝓝 b)) (hab : a < b) :
    (∀ᶠ i in l, p i < q i) ∧
    Tendsto (fun i => ((q i - p i : ℕ):ℝ) / N i) l (𝓝 (b-a)) := by
  have ht : ∀ᶠ i in l, p i < q i := by
    filter_upwards [hn.eventually_gt_atTop 0,hp.eventually_lt hq hab] with i hi h
    rw [div_lt_div_iff_of_pos_right (by positivity)] at h
    exact_mod_cast h
  refine ⟨ht,(hq.sub hp).congr' ?_⟩
  filter_upwards [ht] with i hi
  rw [Nat.cast_sub hi.le,sub_div]

theorem PlaneLimit.later (h : PlaneLimit C d K a x) (hn : Tendsto N l atTop)
    (ha : 0 < a) (hab : a < b)
    (he : ∀ k : ι → ℕ, Tendsto (fun i => (k i:ℝ) / N i) l (𝓝 (b-a)) →
      Advances C D k x y) : PlaneLimit D d K b y := by
  intro q hq
  let p (i : ι) := ⌊a * N i⌋₊
  have hp := radius_limit hn ha
  obtain ⟨h₁,h₂⟩ := time_order hn hp hq hab
  have hk := he _ h₂
  have ht := (h p hp).add ((show Tendsto _ l (𝓝 (0:ℝ)) from hk).comp
    (tendsto_snd.mono_left curry_le_prod))
  rw [zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (eventually_curry_iff.mpr ?_) ht
  refine .of_forall fun j => ?_
  filter_upwards [h₁,((tendsto_nat_floor_mul_atTop _ ha).comp hn).eventually_ge_atTop 1]
    with i hi hi'
  change p i < q i at hi
  change 1 ≤ p i at hi'
  have hg : planeSignal d K q (j,i) =
      (transition^(q i - p i)) (planeSignal d K p (j,i)) := by
    unfold planeSignal
    rw [map_smul]
    have hu := transition_pow (below hi' (K j i)) (q i-p i)
    rw [Nat.add_sub_of_le hi.le] at hu
    exact congrArg (_ • ·) hu
  rw [hg]
  exact (dist_triangle _ _ _).trans (add_le_add (heat_le transition_bound _ _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
