module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coordinate
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Complex log-odds coordinates near the physical crossing point.
The branch agrees with the positive radial coordinate on the real
axis and is compatible with conjugation near the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch

open Complex Filter
open scoped Topology ComplexConjugate

def base (z : ℂ) : ℂ := 1 + exp (4 * z)

def radical (z : ℂ) : ℂ := sqrt (base z)

/-- The physical complex radial coordinate. -/
def rho (z : ℂ) : ℂ := (radical z - 1) / (radical z + 1)

/-- Half the normalized complex logarithm of the radial coordinate. -/
def phi (z : ℂ) : ℂ := (log (rho z) - Real.log (radius 0)) / 2

theorem base_real (t : ℝ) : base t = ↑(1 + Real.exp (4 * t)) := by
  simp only [base, ofReal_add, ofReal_one, ofReal_exp, ofReal_mul, ofReal_ofNat]

open scoped ComplexOrder in
theorem radical_real (t : ℝ) : radical t = ↑(root t) := by
  rw [radical, base_real, sqrt_of_nonneg (zero_le_real.mpr (by positivity)), ofReal_re, root]

theorem rho_real (t : ℝ) : rho t = ↑(radius t) := by
  simp only [rho, radical_real, radius, ofReal_div, ofReal_add, ofReal_sub, ofReal_one]

theorem phi_real (t : ℝ) : phi t = ↑(phase t) := by
  rw [phi, rho_real, ← ofReal_log (radius_mem t).1.le, phase, ofReal_div, ofReal_sub, ofReal_ofNat]

@[simp] theorem phi_zero : phi 0 = 0 := by
  simpa only [ofReal_zero, phase_zero] using phi_real 0

/-- The three branch conditions used in the continuation. -/
structure Regular (z : ℂ) : Prop where
  source : base z ∈ slitPlane
  denom : radical z + 1 ≠ 0
  target : rho z ∈ slitPlane

theorem regular_real (t : ℝ) : Regular t where
  source := by rw [base_real, ofReal_mem_slitPlane]; positivity
  denom := by rw [radical_real, ← ofReal_one, ← ofReal_add, ofReal_ne_zero]
              exact (add_pos (root_pos t) zero_lt_one).ne'
  target := by rw [rho_real, ofReal_mem_slitPlane]; exact (radius_mem t).1

variable {z : ℂ}

theorem radical_diff (h : base z ∈ slitPlane) : DifferentiableAt ℂ radical z :=
  (differentiableAt_sqrt h).comp z (show DifferentiableAt ℂ base z by unfold base; fun_prop)

theorem Regular.rho_diff (h : Regular z) : DifferentiableAt ℂ rho z :=
  ((radical_diff h.source).sub_const _).div ((radical_diff h.source).add_const _) h.denom

theorem Regular.phi_diff (h : Regular z) : DifferentiableAt ℂ phi z :=
  ((h.rho_diff.clog h.target).sub_const _).div_const _

theorem regular_zero : Regular 0 := by simpa only [ofReal_zero] using regular_real 0

theorem regular_near : ∀ᶠ z in 𝓝 (0 : ℂ), Regular z := by
  have hb : Continuous base := by unfold base; fun_prop
  have hd : ContinuousAt (fun z => radical z + 1) 0 :=
    (radical_diff regular_zero.source).continuousAt.add continuousAt_const
  filter_upwards [hb.continuousAt.eventually (isOpen_slitPlane.mem_nhds regular_zero.source),
    hd.eventually_ne regular_zero.denom,
    regular_zero.rho_diff.continuousAt.eventually (isOpen_slitPlane.mem_nhds regular_zero.target)]
      with z hs hn ht
  exact ⟨hs, hn, ht⟩

theorem Regular.phi_conj (h : Regular z) : phi (conj z) = conj (phi z) := by
  have hb : base (conj z) = conj (base z) := by
    simp only [base, map_add, map_one, ← exp_conj, map_mul, map_ofNat]
  have hd : radical (conj z) = conj (radical z) := by
    rw [radical, radical, hb, Complex.sqrt, Complex.sqrt,
      conj_cpow _ _ (slitPlane_arg_ne_pi h.source), map_inv₀, map_ofNat]
  have hr : rho (conj z) = conj (rho z) := by
    simp only [rho, hd, map_div₀, map_sub, map_add, map_one]
  rw [phi, hr, log_conj _ (slitPlane_arg_ne_pi h.target), phi, map_div₀, map_sub,
    conj_ofReal, map_ofNat]

theorem Regular.odds (h : Regular z) : 4 * rho z / (1 - rho z) ^ 2 = exp (4 * z) := by
  have hs : radical z ^ 2 = 1 + exp (4 * z) := by
    rw [radical, sqrt_eq_exp (slitPlane_ne_zero h.source), sq, ← exp_add, add_halves,
      exp_log (slitPlane_ne_zero h.source), base]
  have hn := h.denom
  have he : 1 - rho z = 2 / (radical z + 1) := by
    unfold rho
    field_simp
    ring
  rw [he, rho, show exp (4 * z) = radical z ^ 2 - 1 by rw [hs]; ring]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch
