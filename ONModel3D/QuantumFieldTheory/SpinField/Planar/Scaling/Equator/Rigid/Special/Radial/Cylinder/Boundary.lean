module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Height
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! End and side terms of a cylindrical test on one open half slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Regular (q d : ℝ) (F : ℝ → ℂ → Fin 3 → E) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 9*d/8 → ∀ z : ℂ, ‖z‖ ≤ 5*q → ∀ i : Fin 3,
    ContinuousAt (fun p : ℝ × ℂ => F p.1 p.2 i) (τ,z)

def EdgeBound (q d : ℝ) (F : ℝ → ℂ → Fin 3 → E) (M : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 9*d/8 → ∀ z : ℂ, 4*q ≤ ‖z‖ → ‖z‖ ≤ 5*q → ∀ i : Fin 3,
    i ≠ 2 → ‖F τ z i‖ ≤ M

def edge (q : ℝ) (F : ℝ → ℂ → Fin 3 → E) (τ : ℝ) (z : ℂ) : E :=
  fderiv ℝ (plateAt q) z Complex.I • F τ z 0 + fderiv ℝ (plateAt q) z 1 • F τ z 1

def cap (q d : ℝ) (F : ℝ → ℂ → Fin 3 → E) : E :=
  ∫ τ in Ioc 0 (9*d/8), pulse d τ • ∫ z : ℂ, plateAt q z • F τ z 2

def side (q d : ℝ) (F : ℝ → ℂ → Fin 3 → E) : E :=
  ∫ τ in Ioc 0 (9*d/8), height d τ • ∫ z : ℂ, edge q F τ z

variable {q d : ℝ} {F : ℝ → ℂ → Fin 3 → E} {τ : ℝ} {z : ℂ}

theorem plate_outer (hq : 0 < q) (hz : 5*q < ‖z‖) :
    plateAt q =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  exact plateAt_zero hq hy.le

theorem plate_inner (hq : 0 < q) (hz : ‖z‖ < 4*q) :
    plateAt q =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  exact plateAt_one hq hy.le

theorem edge_zero (hq : 0 < q) (hz : 5*q < ‖z‖ ∨ ‖z‖ < 4*q)
    (F : ℝ → ℂ → Fin 3 → E) (τ : ℝ) : edge q F τ z = 0 := by
  have h : fderiv ℝ (plateAt q) z = 0 := by
    rcases hz with hz | hz
    · rw [(plate_outer hq hz).fderiv_eq,fderiv_const_apply]
    · rw [(plate_inner hq hz).fderiv_eq,fderiv_const_apply]
  simp [edge,h]

theorem Regular.cap_continuous (h : Regular q d F) (hq : 0 < q)
    (hτ : τ ∈ Ioc 0 (9*d/8)) (z : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ => plateAt q p.2 • F p.1 p.2 2) (τ,z) := by
  by_cases hz : ‖z‖ ≤ 5*q
  · exact ((plateAt_smooth q).continuous.comp continuous_snd).continuousAt.smul
      (h _ hτ.1 hτ.2 z hz 2)
  refine (continuousAt_const (y := (0:E))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (plate_outer hq (not_le.mp hz))] with p hp
  change plateAt q p.2 = 0 at hp
  simp [hp]

theorem Regular.edge_continuous (h : Regular q d F) (hq : 0 < q)
    (hτ : τ ∈ Ioc 0 (9*d/8)) (z : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ => edge q F p.1 p.2) (τ,z) := by
  by_cases hz : ‖z‖ ≤ 5*q
  · have hc (a : ℂ) : Continuous (fun p : ℝ × ℂ => fderiv ℝ (plateAt q) p.2 a) :=
      ((plateAt_smooth q).continuous_fderiv (by simp)).clm_apply continuous_const |>.comp continuous_snd
    exact ((hc Complex.I).continuousAt.smul (h _ hτ.1 hτ.2 z hz 0)).add
      ((hc 1).continuousAt.smul (h _ hτ.1 hτ.2 z hz 1))
  refine (continuousAt_const (y := (0:E))).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.norm.continuousAt).eventually (lt_mem_nhds (not_le.mp hz))] with p hp
  exact edge_zero hq (.inl hp) F p.1

theorem Regular.cap_slice (h : Regular q d F) (hq : 0 < q) (hτ : τ ∈ Ioc 0 (9*d/8)) :
    Integrable (fun z => plateAt q z • F τ z 2) := by
  have hc : Continuous (fun z => plateAt q z • F τ z 2) :=
    continuous_iff_continuousAt.mpr fun z =>
      (h.cap_continuous hq hτ z).comp (f := fun z : ℂ => (τ,z)) (continuous_const.prodMk continuous_id).continuousAt
  exact hc.integrable_of_hasCompactSupport (plateAt_compact hq).smul_right

theorem Regular.edge_slice (h : Regular q d F) (hq : 0 < q) (hτ : τ ∈ Ioc 0 (9*d/8)) :
    Integrable (edge q F τ) := by
  have hc : Continuous (edge q F τ) :=
    continuous_iff_continuousAt.mpr fun z =>
      (h.edge_continuous hq hτ z).comp (f := fun z : ℂ => (τ,z)) (continuous_const.prodMk continuous_id).continuousAt
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0:ℂ) (5*q)) fun z hz =>
      edge_zero hq (.inl (not_le.mp (mt mem_closedBall_zero_iff.mpr hz))) F τ)

theorem Regular.cap_plane (h : Regular q d F) (hq : 0 < q) :
    ContinuousOn (fun τ => ∫ z, plateAt q z • F τ z 2) (Ioc 0 (9*d/8)) := by
  refine continuousOn_integral_of_compact_support (f := fun τ z => plateAt q z • F τ z 2)
    (isCompact_closedBall (0:ℂ) (5*q))
    (fun p hp => (h.cap_continuous hq hp.1 p.2).continuousWithinAt) ?_
  intro τ z _ hz
  rw [plateAt_zero hq (not_le.mp (mt mem_closedBall_zero_iff.mpr hz)).le,zero_smul]

theorem Regular.side_plane (h : Regular q d F) (hq : 0 < q) :
    ContinuousOn (fun τ => ∫ z, edge q F τ z) (Ioc 0 (9*d/8)) :=
  continuousOn_integral_of_compact_support (f := edge q F)
    (isCompact_closedBall (0:ℂ) (5*q))
    (fun p hp => (h.edge_continuous hq hp.1 p.2).continuousWithinAt)
    (fun τ _ _ hz => edge_zero hq (.inl (not_le.mp (mt mem_closedBall_zero_iff.mpr hz))) F τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
