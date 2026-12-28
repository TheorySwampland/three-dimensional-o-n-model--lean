module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import Mathlib.Tactic.Linarith

/-! After stationarity, every probe law can be realized on any fixed
logarithmic mesh. On the dyadic mesh a lower bound for the sharp
box gap then gives a strict deficit for every law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical NonGaussian MeasureTheory Orbit
open Selection.Speed (time spacing mesh)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m : FieldLaw 2 → ℝ} {b : ℝ → ℝ} {t₀ : ℝ} {P : FieldLaw 2}

namespace Global

/-- The same mesh index works for all mixed moments, for arbitrary
positive step and arbitrary origin of logarithmic time. -/
theorem realization (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p) (s₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (v j))) P := by
  obtain ⟨t, ht, hY⟩ := ((probe_trajectory hν hS hp).mem P).mp hP
  obtain ⟨v, hv, hwin⟩ := Selection.Speed.exists_preceding s₀ hℓ ht
  have ha : Vanishing (mesh s₀ ℓ ∘ v) := (Selection.Speed.vanishing_mesh s₀ hℓ).comp hv
  refine ⟨v, hv, Selection.probe_limit_of_tendsto hν hS hp ha ?_⟩
  intro V hV
  let Y := law ν S (probeUnit ν S p)
  have hU : Y ⁻¹' V ∈ atBot ⊓ comap Y (𝓝 P) := mem_inf_of_right (preimage_mem_comap hV)
  have hu := fixed_window hν hS hp ht hY (h.scales hν hS hp hP) hU ℓ zero_lt_one
  apply mem_map.mpr
  filter_upwards [hwin, hu] with i hi hi'
  have hd : |time s₀ ℓ (v i) - t i| ≤ ℓ :=
    abs_le.mpr ⟨by linarith only [hi.2], by linarith only [hi.1, hℓ]⟩
  have hhit := (hi' _ hd).1
  rw [add_sub_cancel] at hhit
  exact hhit

private theorem dyadic (n : ℕ) : mesh 0 (Real.log 2) n = Harmonic.Magnetic.mesh n := by
  apply Subtype.ext
  change Real.exp (-(0 + Real.log 2 * n)) = ((2 : ℝ) ^ n)⁻¹
  rw [zero_add, Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log two_pos]

/-- A dyadic gap suffices. No bound at intermediate radii, and no
comparison of the exponents of two limits, is used here. -/
theorem strict_of_dyadic_gap (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ᶠ j : ℕ in atTop, ε ≤ Charge.gap ν (2 ^ j)) :
    HasNonGaussianMarginal P ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
        fourthCumulant P e f < 0 := by
  obtain ⟨v, hv, hl⟩ := h.realization hν hS hp hP 0 (Real.log_pos one_lt_two)
  simp only [dyadic] at hl
  apply strict_of_mesh_gap hν hS hp (Harmonic.Magnetic.vanishing hv) hl.1 hε
  simpa only [Function.comp_apply, Harmonic.Magnetic.radius] using hv.eventually hg

end Global

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
