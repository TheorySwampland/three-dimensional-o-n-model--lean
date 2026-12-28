module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.BallChart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Observation

/-! Pointwise heat decay from the one-sided mass estimate and local
spatial charts. No hypothesis on derivatives of a window average or
on its value at zero width enters this estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor

open Critical Collision Filter MeasureTheory Set NonGaussian
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t Δ e M ε : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}

/-- The chart for an isolated heat insertion has a fixed relative
radius. Its bound may grow by any one fixed power. -/
def Charts (Y : ℝ → Set (Observation h)) (M : ℝ) : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ s : ℝ in atTop, ∀ x ∈ Y s,
    Ball.Chart x.z (c*s) (D * s ^ M) (density h x.pair 0)

variable {Y : ℝ → Set (Observation h)}

theorem Charts.localWindow (hy : Charts Y M) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0)) :
    DipoleData.Local (fun s =>
      (fun x : Observation h => x.data hf hν hS hp hT hr hd ht hz) '' Y s) M := by
  obtain ⟨c,D,hc,hD,hc'⟩ := hy
  intro j
  let L : ℝ := (j+2).factorial * (2*D) / (1/2:ℝ) ^ (j+2)
  let K := max L (max (c^3 * Ball.mass)⁻¹ (3*t*(3-e))⁻¹)
  have hl : L ≤ K := le_max_left _ _
  have hK : 0 < K := lt_of_lt_of_le (by unfold L; positivity) hl
  refine ⟨K,hK,?_⟩
  filter_upwards [hc',eventually_gt_atTop 0] with s hs hs' d hd'
  obtain ⟨x,hx,rfl⟩ := hd'
  have hw := Ball.window x.z hc hs'
  have hp' := (hs x hx).probe (mul_pos hc hs') (by positivity) j
  refine ⟨_,⟨hw.integral,hw.unit,hw.nonneg,?_,hw.shrink⟩,
    (le_max_right _ _).trans (le_max_right _ _),
    ⟨hp'.smooth,fun a ha => (hp'.bound a ha).trans ?_⟩⟩
  · intro a ha
    exact (hw.height a ha).mono fun _ hm =>
      hm.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (by positivity))
  · refine le_trans (b := L * s^M) ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
    exact le_of_eq (by unfold L; ring)

/-- Uniform point part of the one-sided budget for actual normalized
bond insertions in unbounded families of dipoles. -/
theorem Charts.point (hy : Charts Y M) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ x ∈ Y s,
      |density h x.pair 0 x.z| ≤ C * s ^ (-3+ε) := by
  obtain ⟨C,hC,hb⟩ := (hy.localWindow hf hν hS hp hT hr hd ht hz).estimate
    hν hS hp hT ht hg hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with s hs x hx
  exact hs _ ⟨_,⟨x,hx,rfl⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor
