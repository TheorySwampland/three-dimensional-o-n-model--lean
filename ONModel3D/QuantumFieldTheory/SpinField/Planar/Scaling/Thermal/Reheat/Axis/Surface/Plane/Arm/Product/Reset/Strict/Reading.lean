module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict

/-! Keep a diagonal nonnegative when passing to the limiting thermal reading.
A reading vanishes on the vacuum exactly when its limit vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Equator.Loop.Time.Light
open Collar (Reads mix_wave eventually_fit)
open Planar.Recovery.Plane.Arm.Product.Reset (rule_abs)

export Planar.Recovery.Plane.Arm.Product.Reset (limit_vector)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index}

include r in
omit [IsProbabilityMeasure ρ] in
/-- A nonnegative diagonal has a reading with a nonnegative limit. -/
theorem exists_nonneg [IsProbabilityMeasure ρ] {D : Set ℂ} {s : ℕ → Reading} {σ : Field 2 → ℝ}
    (hv : (V : Filter Index) ≤ mesh U) (hs : Reads ρ π G a U D s σ)
    {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1) (h₀ : ∀ p w, 0 ≤ f p w)
    (h : Law.op V f hf (Ultra.vector V (Surface.state β)) = Magnetic.op V s (Ultra.vector V (Surface.state β))) :
    ∃ (s' : ℕ → Reading) (σ' : Field 2 → ℝ), Reads ρ π G a U D s' σ' ∧ (∀ φ, 0 ≤ σ' φ) ∧
      Law.op V f hf (Ultra.vector V (Surface.state β)) = Magnetic.op V s' (Ultra.vector V (Surface.state β)) := by
  refine ⟨_, _, Collar.Reads.mix rule_abs r.mesh r.field hs hs, fun φ => le_min zero_le_one (abs_nonneg _), ?_⟩
  rw [← op_reading] at h ⊢
  refine (state_eq_iff β V _ _ _ _).mpr (squeeze_zero' (.of_forall fun p => Finset.sum_nonneg fun w _ =>
    mul_nonneg (UniqueCFT.Entropy.weight_nonneg _ _) (sq_nonneg _)) ?_ ((state_eq_iff β V _ _ _ _).mp h))
  filter_upwards [hv (eventually_fit U s)] with p hp
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (UniqueCFT.Entropy.weight_nonneg _ _)
  rw [mix_wave _ _ _ _ hp hp, min_eq_right ((s p.1).abs_wave_le_one p w)]
  refine sq_le_sq.mpr ?_
  rw [← abs_of_nonneg (h₀ p w)]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h₀ p w)])

variable {t : ℕ → ℝ} {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {J : space μ →ₗᵢ[ℂ] Hilbert β hv ht} (l : Link ρ β μ π G hv ht J)

include l in
omit [IsProbabilityMeasure ρ] in
/-- A reading annihilates the vacuum exactly when its limit vanishes. -/
theorem reads_zero {D : Set ℂ} {b : ℕ → Reading} {f : Field 2 → ℝ} (hb : Reads ρ π G a U D b f) :
    Magnetic.op V b (Ultra.vector V (Surface.state β)) = 0 ↔ f =ᵐ[μ.toMeasure] 0 := by
  obtain ⟨x, hx⟩ := limit_vector (μ := μ) hb
  rw [l.represented_along b x hx hb.2.2.2, map_eq_zero_iff _ (LinearIsometry.injective _),
    map_eq_zero_iff _ (LinearIsometry.injective _)]
  constructor
  · intro h₀
    have hz : ⇑x.val =ᵐ[μ.toMeasure] 0 := by
      rw [h₀]
      exact Lp.coeFn_zero ℂ 2 μ.toMeasure
    filter_upwards [hx, hz] with φ h₁ h₂
    exact Complex.ofReal_eq_zero.mp (h₁.symm.trans h₂)
  · intro h₀
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hx, h₀, Lp.coeFn_zero ℂ 2 μ.toMeasure] with φ h₁ h₂ h₃
    exact h₁.trans ((congrArg Complex.ofReal h₂).trans (Complex.ofReal_zero.trans h₃.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
