module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Spectrum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Read two radii of an actual lattice peak on a common physical
plane. The extraction can depend on the requested lag. No spectral
resolution of the postcomposed mirror map is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory NonGaussian Real Stress.Fixed
open Equator.Peak.Wall (Table Template terminal)
open Selection.Observation.Estimate.Discrete (Raw signal)
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : ℝ → ℝ}

/-- The lattice observable stays at the original scale while the
terminal mirror moves. The dilation removed from the board is an
isometry and hence does not occur in the two scalar limits. -/
def Samples (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (Y : ℝ → FieldLaw 2) (Q : FieldLaw 2) (t₀ η γ : ℝ)
    (S : ℝ → E →L[ℝ] E) (J : E →ₗ[ℝ] F) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
    (∀ i, exponential b t₀ η (s i) ≤ 2 * b (s i)) →
    (∀ i, error γ (s i) ≤ b (s i)) → Tendsto (Y ∘ s) atTop (𝓝 Q) →
    ∀ z : ℝ, ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∃ y : ℝ → F, Board S J y η ∧
      Tendsto (fun i => Shell.mirror μ (T.X (s i)) (terminal (s i)) / b (s i)) l (𝓝 ‖y 0‖) ∧
      Tendsto (fun i => Shell.mirror μ (T.X (s i)) (terminal (s i+z)) / b (s i)) l (𝓝 ‖y z‖)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {Y : ℝ → FieldLaw 2} {Q : FieldLaw 2}
    {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K γ η : ℝ}
    {S : ℝ → E →L[ℝ] E} {J : E →ₗ[ℝ] F}

theorem Samples.persistent (h : Table V T α κ ξ t₀ K) (hμ : IsFreeBoundaryState betaChi μ)
    (hγ : 0 < γ) (hγξ : γ < ξ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hscale : ∀ y, Board S J y η → ∀ z, ‖y z‖ = exp (-(4*z)) * ‖y 0‖)
    (hsamp : Samples μ T Y Q t₀ η γ S J) :
    ∃ c > (0:ℝ), Persistent Y Q (signal V) t₀ η γ c := by
  obtain ⟨a,ha,hunit⟩ := h.peak_unit hμ Current.bounded_twist hγ hγξ
  refine persistent_of_lower h hμ hγ hγξ hη ?_
  intro s hs hp he hy q
  let z := q + log 16
  obtain ⟨l,hl,hle,y,hb,h₀,hz⟩ := hsamp s hs hp he hy z
  have hpos : 0 < ‖y 0‖ :=
    ha.trans_le (ge_of_tendsto h₀ (((hs.eventually hunit).mono fun i hi =>
      hi η hη.1 hη.2 (hp i) (he i)).filter_mono hle))
  have hh : (1/2) * exp (-(4*z)) * ‖y 0‖ < ‖y z‖ := by
    rw [hscale y hb z,mul_assoc,one_div,inv_mul_eq_div]
    exact half_lt_self (mul_pos (exp_pos _) hpos)
  have hu := (h₀.const_mul _).eventually_lt hz hh
  apply Frequently.filter_mono _ hle
  apply Eventually.frequently
  filter_upwards [hu] with i hi
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right ((error_pos _ _).trans_le (he i))] at hi
  exact hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
