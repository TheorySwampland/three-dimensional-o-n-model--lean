module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Weak

/-! Transfer fixed-depth finite letter measurements from positive
source trials to the generated stationary field. Translation
symmetry is tested by a scalar difference before taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Reference MeasureTheory
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)} {M : SpinTest 2 → ℝ}

def Symmetric (T : ∀ n, Tilt (Ω n)) : Prop :=
  ∀ i f, ∀ᶠ t : ℝ in 𝓝 0,
    Tendsto (fun n => (T n).ratio (t • Reference.translate i f) - (T n).ratio (t • f))
      atTop (𝓝 0)

theorem translation (h : Tilt.Calibration T p M) (hs : Symmetric T) :
    Translation (line M) := by
  intro i f
  filter_upwards [h.ratio_limit (Reference.translate i f),h.ratio_limit f,hs i f]
    with t h₁ h₂ he
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂) he)

variable [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]
    {μ : FieldLaw 2}

theorem trial_limit (h : Tilt.Calibration T p M) (hm : Reference.Generates (line M) μ) :
    Tendsto (fun n => (T n).law) atTop (𝓝 μ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.small.bounded (mul_nonneg h.nonneg (Real.exp_pos _).le) h.ratio_bound)
  obtain ⟨ν,hν,hw⟩ := ((h.small.approaches h.ratio_limit).comp (tendsto_add_atTop_nat N)).realize
    h.continuous (fun n => hN _ (Nat.le_add_left _ _))
  rw [hm.unique hν]
  exact (tendsto_add_atTop_iff_nat N).mp hw.1

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} (K : Channel b A) {U : Reader A}

theorem trial_read (h : Tilt.Calibration T p M) (hm : Reference.Generates (line M) μ)
    (hr : Meet.Restart.Regular U) (k : ℕ) (s : Finset Site) (a : ↥s → A) :
    Tendsto (fun n => K.advance^[k] (U.initial (T n).law) s a) atTop
      (𝓝 (entries (K.push^[k] (U.sensor.draw μ)) s a)) := by
  simp_rw [← Reader.depth]
  induction k generalizing s a with
  | zero => exact hr.weak (trial_limit h hm) _ _
  | succ k ih =>
    simp only [Function.iterate_succ_apply',Channel.entries_advance,Channel.advance]
    exact tendsto_finsetSum _ fun y _ => (ih _ y).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
