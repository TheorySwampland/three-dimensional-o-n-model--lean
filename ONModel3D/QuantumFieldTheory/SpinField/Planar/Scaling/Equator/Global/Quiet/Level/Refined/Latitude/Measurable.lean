module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! Relative entropy in a moving bounded region. Detection by a
countable set of interior probes suffices also for two distinct states,
since a common sequence of matrices recovers both vector evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner (Rotations Polar)
open Corner.Shape (outer)
open Corner.Mix (Admissible)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T c : ℝ} {η : ℝ × ℝ → ℝ}

open Corner.Average (OrderedLayer Window avg)
open MeasureTheory
open UniqueCFT.Entropy.Sweep (orientation)

variable {K B : ℝ} {f : C(Circle, ℝ)}
open Loop (Weight)

open UniqueCFT.Entropy.Sweep (ProbeIndex probeBase exists_probe_exhaustion)
open Corner.Mix (reading reading_mono reading_tendsto)

variable {Z : Type*} [MeasurableSpace Z] {F : Z → Set ℂ}

theorem admissible_bounded (p : Polar G x) {A : Set ℂ} (hb : Bornology.IsBounded A) :
    Admissible (planeNet G.net A) x G.vacuum := by
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hb
  have hl : A ⊆ ball (0:ℂ) (|K|+1) := fun z hz =>
    mem_ball_zero_iff.mpr ((hK z hz).trans_lt ((le_abs_self K).trans_lt (lt_add_one _)))
  exact (p.finite _ (by positivity)).mono p.vacuum (planeNet_monotone _ hl)

variable [TopologicalSpace.SeparableSpace H]

theorem measurable_reading (p : Polar G x) (q : Seamless (planeNet G.net)) (d : Read.Detected F) :
    Measurable fun z => Corner.Mix.reading (planeNet G.net (F z)) x G.vacuum := by
  apply measurable_of_Ioi
  intro y
  let c (A : Set ℂ) := Corner.Mix.reading (planeNet G.net A) x G.vacuum
  suffices (fun z => c (F z)) ⁻¹' Ioi y =
      ⋃ i : ProbeIndex, {z | closure (probeBase i) ⊆ F z} ∩ (fun _ : Z => c (probeBase i)) ⁻¹' Ioi y by
    change MeasurableSet ((fun z => c (F z)) ⁻¹' Ioi y)
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (d.valid _).inter (measurableSet_Ioi.preimage (measurable_const (a := c (probeBase i))))
  ext z
  constructor
  · intro hy
    obtain ⟨u,hu⟩ := exists_probe_exhaustion (d.opened z)
    obtain ⟨S,hs,hS⟩ := hu.matrices q.planar (q.cover 1 one_pos) (d.opened z) (d.bounded z)
    have ht := reading_tendsto (admissible_bounded p (d.bounded z)) p.vacuum
      (Corner.Linear.recovers hS _ _)
    obtain ⟨n,hn⟩ := (ht.eventually_const_lt (show y < c (F z) from hy)).exists
    have hb := (d.bounded z).subset (subset_closure.trans (hu.inside n))
    exact mem_iUnion.mpr ⟨u n,hu.inside n,hn.trans_le
      (reading_mono (admissible_bounded p hb) p.vacuum (hs n))⟩
  · intro h
    obtain ⟨i,hi,hy⟩ := mem_iUnion.mp h
    exact lt_of_lt_of_le hy (polar_mono p (d.bounded z) (subset_closure.trans hi))

theorem measurable_tube (p : Polar G x) (q : Seamless (planeNet G.net)) (h : ℝ) :
    Measurable fun z : patch => tubeCost G x z.val.1 z.val.2 h :=
  measurable_reading p q (Read.moving_arc 0 h).placed.detected

theorem Short.weighted (l : Short 1 h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (q : Seamless (planeNet G.net)) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Integrable fun z => η z * tubeCost G (ξ T) z.1 z.2 h :=
  Read.weighted hw hs (measurable_tube p q h) (.of_forall fun _ hz =>
    l.bound_cost p hg hz.1 hz.2)

omit [TopologicalSpace.SeparableSpace H] in
theorem weighted_base (p : Polar G x) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Integrable fun z => η z * base G x z.2 0 := by
  have hf := (ordered p).rising 0
  refine Read.weighted (C := size G x) hw hs (hf.mono.measurable.comp
    (measurable_snd.comp measurable_subtypeVal)) (.of_forall fun z _ => ?_)
  rw [abs_of_nonneg (hf.nonneg _)]
  exact hf.bound _

theorem Short.weighted_response (l : Short 1 h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (q : Seamless (planeNet G.net)) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Integrable fun z => η z * (tubeCost G (ξ T) z.1 z.2 h - base G (ξ T) z.2 0) := by
  simp only [mul_sub]
  exact (l.weighted p hg q hw hs).sub (weighted_base p hw hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
