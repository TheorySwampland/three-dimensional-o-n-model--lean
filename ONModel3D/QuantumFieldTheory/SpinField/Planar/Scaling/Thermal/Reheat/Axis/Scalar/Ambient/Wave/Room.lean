module

public import UniqueCFT.Geometry.Pulse.DevelopBasis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Local

/-! Real lattice products are local under covariant time and spatial translations in the ambient net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave

open Critical Filter MeasureTheory Set
open Critical.Rotation (Plane)
open Equator.Loop.Time.Light.Plane (rectangle)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Turn (Event)
open Local (placed)
open Margin (location)
open Radial (cell_open cell_move slice_cell location_add Shifts)
open Vacuum (network)
open Surface.Lift (Cut)
open UniqueCFT.Geometry.Wedge (Point Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet_open)
open scoped Topology ContDiff

/-- The physical translations of the given clock and the disk localization of its letters. -/
structure Layout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : Ground E) (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (B : Cut → E →L[ℂ] E) : Prop where
  clock : Probe.Clock C G.vacuum
  shifts : Shifts C V
  placement : Surface.Lift.Location G C B
  translates : ∃ U : Translation E, U.Covariant G.net.alg ∧
    (∀ x, U.op x G.vacuum = G.vacuum) ∧ ∀ p : Event, Radial.translate C V p = U.op (location 0 p)

namespace Layout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {V : Plane → E →L[ℂ] E} {B : Cut → E →L[ℂ] E}
    {G : Ground E} (a : Layout G C V B)

local notation "𝒰" => Radial.translate C V

include a

theorem disk {δ : ℝ} (hp : 0 < δ) {e f : ℂ} (hr : ∀ y ∈ rectangle e f, ‖y‖ < δ)
    (b : Cut) (he : b.d = e) (hf : b.e = f) : B b ∈ G.net.alg (Radial.cell δ) := by
  have hb := a.placement.disk b 0 δ hp (by
    rw [he,hf]
    exact fun y hy => mem_ball_zero_iff.mpr (hr y hy))
  rw [planeNet_open _ Metric.isOpen_ball] at hb
  refine G.net.mono ?_ hb
  intro p hp'
  have h₁ : |p.1| < δ :=
    (Complex.abs_im_le_norm _).trans_lt
      (mem_ball_zero_iff.mp (hp' (UniqueCFT.Geometry.Pulse.other_foot_mem p)))
  have h₂ : |p.2.2| < δ :=
    (Complex.abs_im_le_norm _).trans_lt
      (mem_ball_zero_iff.mp (hp' (UniqueCFT.Geometry.Pulse.foot_mem p)))
  have h₃ : ‖UniqueCFT.Geometry.Pulse.position p‖ < δ :=
    mem_ball_zero_iff.mp (hp' (Metric.mem_closedBall_self (abs_nonneg _)))
  have h₄ : ‖(!₂[(p.2.2+p.1)/2,p.2.1] : Plane)‖ = ‖UniqueCFT.Geometry.Pulse.position p‖ := by
    rw [EuclideanSpace.norm_eq,Complex.norm_def,Complex.normSq_apply,Fin.sum_univ_two]
    congr 1
    simp [UniqueCFT.Geometry.Pulse.position,div_pow,sq_abs]
    ring
  rw [Radial.cell,mem_preimage,mem_ball_zero_iff]
  refine max_lt ?_ (h₄.trans_lt h₃)
  change ‖(p.2.2-p.1)/2‖ < δ
  rw [Real.norm_eq_abs,abs_lt]
  rw [abs_lt] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem net_move {S₁ S₂ : Set Point} {p : Event} (h : ∀ x ∈ S₁, x + location 0 p ∈ S₂)
    {D : E →L[ℂ] E} (hD : D ∈ G.net.alg S₁) : 𝒰 p * D * 𝒰 (-p) ∈ G.net.alg S₂ := by
  obtain ⟨U,hU,_,ht⟩ := a.translates
  have h₁ := (hU (location 0 p) S₂ D).mp (G.net.mono (fun x hx => h x hx) hD)
  have h₂ : location 0 (-p) = -location 0 p := by
    have h₃ := location_add p (-p)
    rw [add_neg_cancel] at h₃
    have h₄ : location 0 (0 : Event) = 0 := by simp [location,UniqueCFT.Geometry.Wedge.ofSpaceTime]
    rw [h₄] at h₃
    exact (neg_eq_of_add_eq_zero_right h₃.symm).symm
  rw [ht,ht,h₂]
  exact h₁

theorem translate_star (p : Event) : star (𝒰 p) = 𝒰 (-p) := by
  have hR := a.shifts
  have hC := a.clock
  have h₁ := hC.adjoint (z := (p.1:ℂ)) (by simp)
  rw [Complex.conj_ofReal] at h₁
  rw [Radial.translate,star_mul,hR.adjoint,← h₁]
  have h₂ := hR.clock (-p.2) (z := -(p.1:ℂ)) (by simp)
  rw [h₂.eq,Radial.translate]
  simp

theorem network_move {S₁ S₂ : Set Point} {p : Event} (h : ∀ x ∈ S₁, x + location 0 p ∈ S₂) {x : E}
    (hx : x ∈ network G S₁) : 𝒰 p x ∈ network G S₂ := by
  refine closure_minimal ?_ ((network G S₂).isClosed.preimage (𝒰 p).continuous) hx
  rintro _ ⟨B,hB,hs,rfl⟩
  have h₁ := a.net_move h hB
  have hs' : IsSelfAdjoint (𝒰 p * B * 𝒰 (-p)) := by
    rw [IsSelfAdjoint,star_mul,star_mul,hs.star_eq,a.translate_star p,a.translate_star (-p),neg_neg,mul_assoc]
  have hf : 𝒰 (-p) G.vacuum = G.vacuum := by
    obtain ⟨U,_,hv,ht⟩ := a.translates
    rw [ht,hv]
  have h₂ := UniqueCFT.Modular.selfAdjoint_mem h₁ hs' (G).vacuum
  have h₃ : (𝒰 p * B * 𝒰 (-p)) (G).vacuum = 𝒰 p (B (G).vacuum) :=
    congrArg (fun u => 𝒰 p (B u)) hf
  rw [h₃] at h₂
  exact h₂

/-- Small products are local in a cell. -/
theorem placed_network {δ h₀ δ' : ℝ} (hδ : h₀ + δ ≤ δ') {m : ℕ}
    {B : Fin m → E →L[ℂ] E} (hB : ∀ i, B i ∈ G.net.alg (Radial.cell δ))
    {u : Fin m → ℝ} (hu' : ∀ i, |u i| ≤ h₀) (c : ℂ) :
    (c • placed C B u) G.vacuum + star (c • placed C B u) G.vacuum ∈ network G (Radial.cell δ') := by
  have h₂ (i : Fin m) : C (u i:ℂ) * B i * C (-(u i:ℂ)) ∈ (G).net.alg (Radial.cell δ') := by
    have h₃ := a.net_move (S₁ := Radial.cell δ) (S₂ := Radial.cell δ') (p := (u i,0)) (fun x hx => cell_move hx (by
      have : ‖((u i,0) : Event)‖ = |u i| := by simp [Prod.norm_def]
      linarith only [this,hu' i,hδ])) (hB i)
    have h₀ (s : ℝ) : 𝒰 (s,0) = C (s:ℂ) := by
      simp only [Radial.translate,a.shifts.zero,mul_one]
    have h₄ : -((u i,0) : Event) = (-(u i),0) := by simp
    rw [h₄,h₀,h₀,Complex.ofReal_neg] at h₃
    exact h₃
  have h₃ : placed C B u ∈ (G).net.alg (Radial.cell δ') := by
    refine list_prod_mem fun A hA => ?_
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hA
    exact h₂ i
  exact (UniqueCFT.Modular.split_vacuum (((G).net.alg (Radial.cell δ')).smul_mem h₃ c) (G).vacuum).1

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
