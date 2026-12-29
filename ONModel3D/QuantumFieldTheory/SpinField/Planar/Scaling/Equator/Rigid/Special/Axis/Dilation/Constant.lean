module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Constant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every constant cone reads a heated local vector. Long constant cones
have room for the localization region. The shorter ones follow by moving the
null origin and by the half-sided path of the parabolic cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Sector UniqueCFT.Geometry.RayCut UniqueCFT.Entropy.Sector
open UniqueCFT.Geometry.Cone (vertical)
open UniqueCFT.Modular UniqueCFT.Modular.Logarithm
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt)
open Vacuum (network side Shift Bounded.multiple)
open Filter Set
open scoped Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ a s U : ℝ} {x : E}
    {M : VonNeumannAlgebra E} {F : Profile}

theorem finite_of_regular (h : Regular G.vacuum x M) :
    FiniteForm (localSpace M G.vacuum) x :=
  (finiteForm_standard (standard h.standardAt.1 h.standardAt.2) x).mpr h.finite

theorem form_of_regular (h : Regular G.vacuum x M) :
    form (localSpace M G.vacuum) x = value G.vacuum x M := by
  rw [value_eq h.standardAt]
  exact form_standard (standard h.standardAt.1 h.standardAt.2) x

theorem endpoint_iff (hs : StandardAt M G.vacuum) :
    Endpoint (localSpace M G.vacuum) x ↔ Regular G.vacuum x M :=
  ⟨fun h => ⟨hs, (finiteForm_standard (standard hs.1 hs.2) x).mp h.finite⟩,
    fun h => ⟨Vacuum.standard_space hs, finite_of_regular h⟩⟩

private theorem smaller (K : Kinematics G) (H : Shift G) (hU : 0 < U) (hs : 0 < s) (hsU : s ≤ U)
    (h : FiniteForm (localSpace (side K H U U⁻¹) G.vacuum) x)
    (hW : FiniteForm (network G (wedge U 0 0)) x)
    (hw : FiniteForm (network G (wedge s 0 0)) x) :
    FiniteForm (localSpace (side K H s s⁻¹) G.vacuum) x := by
  have h₀ := (Vacuum.side_finite_iff K H hW _).mp h
  have h₁ := (Vacuum.side_finite_iff K H hW _).mpr h₀.neg
  have h₂ : FiniteForm (localSpace (side K H s 0) G.vacuum) x := by
    rw [Vacuum.side_zero]
    exact hw
  have h₃ := h₂.between h₁ (localSpace_mono (Vacuum.side_anti K H s
    (neg_nonpos.mpr (inv_pos.mpr (mul_pos two_pos hU)).le)) _)
    (localSpace_mono (Vacuum.negative_compare K H hU hs hsU) _)
  have h₄ := ((Vacuum.side_finite_iff K H hw _).mp h₃).neg
  rw [neg_neg] at h₄
  obtain ⟨n,hn⟩ := exists_nat_gt (s⁻¹ * (2*U))
  have hle : s⁻¹ ≤ (n:ℝ) * (2*U)⁻¹ :=
    by rw [← div_eq_mul_inv]; exact (le_div_iff₀ (mul_pos two_pos hU)).mpr hn.le
  exact ((Vacuum.side_finite_iff K H hw _).mpr (h₄.multiple n)).between h₂
    (localSpace_mono (Vacuum.side_anti K H s hle) _)
    (localSpace_mono (Vacuum.side_anti K H s (inv_pos.mpr hs).le) _)

namespace Space

variable (S : Space G T R) (K : Kinematics G)

include S

private theorem long_fits (hU : 2*ρ+4 ≤ U) (hp : 0 < U) :
    Fits T (G.net.alg (core ρ)) (G.net.alg (cone (const U⁻¹))) := by
  refine S.fits (-(U/2),0,(ρ+1)^2+ρ+1) (fun p h₁ h₂ h₃ => ?_)
  rw [mem_cone_const (inv_pos.mpr hp), inv_inv]
  rw [sub_zero] at h₂
  rw [abs_lt] at h₁ h₃
  have hd : 1 ≤ 0 - p.1 := by linarith [h₁.2]
  have hv : p.2.1^2 < (ρ+1)^2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h₂ (abs_nonneg _) two_ne_zero
  have hq : (ρ+1)^2 < p.2.2 := by linarith [h₃.1]
  refine ⟨by change 0 < 0 - p.1; linarith, ?_, by change 0 - p.1 < U; linarith [h₁.1]⟩
  change 0 < p.2.2 - p.2.1^2 / (0-p.1)
  rw [sub_pos, div_lt_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hd ((sq_nonneg (ρ+1)).trans hq.le)]

theorem cone_dual (hp : 0 < U) :
    Fits T (G.net.alg (core ρ)) (G.net.alg (cone (const U⁻¹))).commutant := by
  refine S.fits_dual (s := U) (a := 0) (isOpen_cone _) (fun p h => ?_)
  rw [mem_cone_const (inv_pos.mpr hp), inv_inv] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hv := lt_of_le_of_lt (div_nonneg (sq_nonneg _) h₁.le) (sub_pos.mp h₂)
  change 0 - p.1 < U at h₃
  exact ⟨by linarith, hv⟩

include K

theorem cone_standard (hp : 0 < U) : StandardAt (G.net.alg (cone (const U⁻¹))) G.vacuum := by
  rw [← Vacuum.constant_side K S.shift hp]
  exact Vacuum.side_standard K S.shift _ _

theorem probe_long (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (hU : 2*ρ+4 ≤ U) (hp : 0 < U) :
    Regular G.vacuum x (G.net.alg (cone (const U⁻¹))) :=
  S.probe_regular hτ hx (S.long_fits hU hp) (S.cone_dual hp) (S.cone_standard K hp)

/-- All constant cones have a finite logarithmic moment on heated vectors. -/
theorem probe_constants (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) :
    Constants (network G) x := by
  intro c hc
  have hs := inv_pos.mpr hc
  let U := max c⁻¹ (max 1 (2*ρ+4))
  have hsU : c⁻¹ ≤ U := le_max_left _ _
  have hU : 0 < U := hs.trans_le hsU
  have hl : 2*ρ+4 ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have h₀ := finite_of_regular (S.probe_long K hτ hx hl hU)
  rw [← Vacuum.constant_side K S.shift hU] at h₀
  have h := smaller K S.shift hU hs hsU h₀ (finite_of_regular (S.probe_wedge hτ hx U))
    (finite_of_regular (S.probe_wedge hτ hx c⁻¹))
  rw [Vacuum.constant_side K S.shift hs, inv_inv] at h
  have hst := S.cone_standard K hs
  rw [inv_inv] at hst
  exact ⟨Vacuum.standard_space hst, h⟩

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
