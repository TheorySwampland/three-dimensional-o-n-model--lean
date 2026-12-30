module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Price

/-! Uniform wall estimates for the same lattice vector on every part
of a visit. Both the scale and the amplitude retain their endpoint terms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical Filter NonGaussian Set Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Change.Coarse (trajectory)
open Speed (spacing error)
open Equator.Peak.Curvature (scale)
open Equator.Peak.Wall (Table Template)
open Real (exp log)

variable {ν : Grid.Law} {k : ℕ} {D α κ A ξ β t₀ K C γ c H b : ℝ}

theorem scale_window (hβ : β + β < ξ) {t : ℝ} (ht : 1 ≤ t) {L R u : ℝ}
    (hu : u ∈ Icc (exp (-scale β L R t)) (exp (scale β L R t))) :
    error ξ t ≤ u ∧ |log u| ≤ t^ξ := by
  have hm : scale β L R t ≤ t^ξ :=
    (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le ht hβ.le)
  have he : error ξ t ≤ u := (Real.exp_le_exp.mpr (neg_le_neg hm)).trans hu.1
  have hp := (Speed.error_pos _ _).trans_le he
  exact ⟨he,abs_le.mpr ⟨(Real.le_log_iff_exp_le hp).mpr he,
    (Real.log_le_iff_le_exp hp).mpr (hu.2.trans (Real.exp_le_exp.mpr hm))⟩⟩

/-- The uncorrected divergence has support inside the half wall, is polar,
and satisfies the fourth-power estimate with constant one. -/
theorem initial_price (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A)
    (hU : Change.Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hr : Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    {T : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K) (hβ : 0 < β) (hβξ : β + β < ξ) :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ t : ℝ in atTop, ∀ L R r : ℝ, 0 ≤ r →
      let M := scale β L R t
      let a := Peak.amplitude (signal V) t₀ β r L R t
      let X := vector (spacing t) (V t)
      ∀ u ∈ Icc (exp (-M)) (exp M),
        let s := u * exp t
        (∀ i, Reading ν (s/2) (X i)) ∧ Polar X ∧ m s X ≤ a * (u^4)⁻¹ * max (u^r) (u^(-r)) := by
  intro V
  have hI : Change.Interval V α κ ξ :=
    Change.Uniform.interval (W := Grid.Window.standard k hk) (Y := Grid.heights k D)
      hν hk hA hp h.power h.unit h.room hU (hr.fixed hp)
  filter_upwards [trajectory_local hν hk D hp hA h.power h.room,
    vector_price h hI ((lt_add_of_pos_right _ hβ).trans hβξ),eventually_ge_atTop (1:ℝ)]
    with t hl hv ht L R r hr' M a X u hu s
  obtain ⟨he,hlog⟩ := scale_window hβξ ht hu
  obtain ⟨hread,hpolar⟩ := hl u he
  exact ⟨hread,hpolar,hv L R r hr' u ((Speed.error_pos _ _).trans_le he) hlog⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
