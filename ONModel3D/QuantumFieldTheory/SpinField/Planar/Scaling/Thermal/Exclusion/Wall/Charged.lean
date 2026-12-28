module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Loss

/-! Charged trials from two-point pairings, four signed crossings and a
one-colour reset estimate. The source law has no geometric prefactor.
The two ends may use different detectors and comparison costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory ProbabilityTheory
open NonGaussian (betaChi)
open scoped Topology

def scale (B K : ℕ) (e : Bool) : ℝ := if e then 1 else Ring.inner B K

structure Frame (Ω : Type*) where
  pair : Pair
  record : Bool → Ω → Colour.Local
  miss : Bool × Bool → Set Ω

variable {Ω ι : Type*} [MeasurableSpace Ω] {B K : ℕ}
  {v : Belt Ω B K} {n : ι → ℕ} {l : Filter ι} {b d : ℝ} {f : ι → Frame Ω}

namespace Frame

variable (a : Frame Ω) (v : Belt Ω B K) (m : ℕ)

def event (b : ℝ) (e : Bool) : Set Ω :=
  endpoint v.spin (a.record e) (scale B K e) m b

def trial (b d : ℝ) : Trial Ω := a.pair.trial B K d (a.event v m b) a.miss

def original : Measure Ω := a.pair.original v.spin (v.law m betaChi)

/-- A spin-preserving experiment at criticality. Given the spins, only
the failure probability, rather than the outcome of each bond, needs
to read the intervening region. -/
structure Experiment (b : ℝ) (κ : Kernel (SpinConfiguration 2) Ω) : Prop where
  markov : IsMarkovKernel κ
  law : (v.law m betaChi).toMeasure = vacuum.bind κ
  preserve : ∀ σ, ∀ᵐ ω ∂κ σ, v.spin ω = σ
  measurable : ∀ e, MeasurableSet (a.event v m b e)
  localize : ∀ e, DependsOn (fun σ => κ σ (a.event v m b e)ᶜ) a.pair.region

end Frame

/-- Bounds on the two detector tails are needed only at one accuracy.
Their cost is paid once for each of the four possible resets. -/
structure Detection (l : Filter ι) (v : Belt Ω B K) (n : ι → ℕ) (f : ι → Frame Ω)
    (b : ℝ) (e : Bool) where
  detector : ι → Detector
  C : ℝ
  crossing : ℝ
  low : ℝ
  high : ℝ
  nonneg : 0 ≤ C
  budget : crossing + low + 4 * C * high ≤ 1 / 8
  size : ∀ᶠ i in l, 6 * (detector i).L * (detector i).C * b ≤ 1
  four_bound : ∀ δ > 0, ∀ᶠ i in l,
    ((f i).original v (n i)).real (four v.spin ((f i).record e))ᶜ ≤ crossing + δ
  separation : ∀ δ > 0, ∀ᶠ i in l, ((f i).original v (n i)).real
    ((detector i).low v.spin (scale B K e) (n i)) ≤ low + δ
  vacuum_bound : ∀ δ > 0, ∀ᶠ i in l,
    vacuum.real ((detector i).high (scale B K e) (n i)) ≤ high + δ
  comparison : ∀ δ > 0, ∀ᶠ i in l, ∀ k,
    ((f i).original v (n i)).real
      ((detector i).error v.spin ((f i).record e) (scale B K e) (n i) k) ≤
        C * vacuum.real ((detector i).high (scale B K e) (n i)) + δ

theorem Detection.loss {e : Bool} (D : Detection l v n f b e) (hn : Tendsto n l atTop)
    (ε : ℝ) (hε : 1 / 8 < ε) :
    ∀ᶠ i in l, ((f i).original v (n i)).real ((f i).event v (n i) b e)ᶜ ≤ ε := by
  have ht : 0 < scale B K e := by
    unfold scale
    split
    · exact zero_lt_one
    · exact Ring.inner_pos v.collar v.size
  have hC := D.nonneg
  let δ := (ε - 1 / 8) / (6 + 4 * D.C)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hε) (by positivity)
  have he : δ * (6 + 4 * D.C) = ε - 1 / 8 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hn.eventually (eventually_gt_atTop 0), D.size, D.four_bound δ hδ,
    D.separation δ hδ, D.vacuum_bound δ hδ, D.comparison δ hδ] with i hi hs hf hl hv hc
  have : IsFiniteMeasure ((f i).original v (n i)) := (f i).pair.original_finite v.measurable _
  refine ((D.detector i).loss_bound ((f i).original v (n i)) ht hi hs hc).trans ?_
  linarith only [hf, hl, mul_le_mul_of_nonneg_left hv hC, he, D.budget]

/-- The total mass comes directly from the source two-point limit. All
failures are estimated before replacing the sources by the two wall
predictions. -/
theorem charged (hn : Tendsto n l atTop)
    (hex : ∀ᶠ i in l, ∃ κ, (f i).Experiment v (n i) b κ)
    (hpair : Tendsto (fun i => ∫ σ, (f i).pair.source σ ∂vacuum) l (𝓝 1))
    (hd : ∀ e, Nonempty (Detection l v n f b e)) :
    Charged l v n d (fun i => (f i).trial v (n i) b d) where
  finite := .of_forall fun i => (f i).pair.finite v.measurable _
  total := by
    apply (show Tendsto (fun i => weight B K d * ∫ σ, (f i).pair.source σ ∂vacuum)
      l (𝓝 (weight B K d)) by simpa using hpair.const_mul (weight B K d)).congr'
    filter_upwards [hex] with i hi
    obtain ⟨κ, hκ⟩ := hi
    have := hκ.markov
    exact ((f i).pair.total_real v.measurable (map_spin v.measurable hκ.law hκ.preserve)).symm
  loss := by
    intro e ε hε
    obtain ⟨D⟩ := hd e
    filter_upwards [hex, D.loss hn ε hε] with i hi hl
    obtain ⟨κ, hκ⟩ := hi
    refine ((f i).pair.event_real v.measurable hκ.law hκ.preserve
      (hκ.measurable e).compl (hκ.localize e)).trans_le ?_
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left hl (weight_pos v.collar v.size).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
