module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Read

/-! True digit cylinders and the reweighting factors of matrix units are
admissible weak-limit tests, including after lattice time translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter MeasureTheory Set StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Equator.Plane (Bit word)
open Equator.Plane.Bridge (Row hit hit_iff sideFactor sideFactor_continuous)
open Recovery.Plane.Sheet.Mirror (Gate reflection)
open scoped Topology BigOperators

local notation "Config" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

include hν in
theorem ae_hit_locally_constant {s : Finset Bit} (a : Row s) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ᶠ τ in 𝓝 σ, (τ ∈ hit a ↔ σ ∈ hit a) := by
  filter_upwards [ae_digit_locally_constant hν] with σ hσ
  have hw : ∀ᶠ τ in 𝓝 σ, ∀ i : ↥s, word τ i = word σ i :=
    eventually_all.mpr fun i => hσ _ _
  filter_upwards [hw] with τ hτ
  rw [hit_iff,hit_iff]
  exact forall_congr' fun i => by rw [hτ i]

include hν in
theorem ae_continuousAt_hit {s : Finset Bit} (a : Row s) {Y : Type*} [Zero Y] [TopologicalSpace Y]
    {F : Config → Y} (hF : ∀ᵐ σ ∂ν.toMeasure, ContinuousAt F σ) :
    ∀ᵐ σ ∂ν.toMeasure, ContinuousAt ((hit a).indicator F) σ := by
  filter_upwards [ae_hit_locally_constant hν a,hF] with σ hs hc
  by_cases h : σ ∈ hit a
  · exact hc.congr (hs.mono fun τ hτ => (indicator_of_mem (hτ.mpr h) _).symm)
  · exact continuousAt_const.congr (hs.mono fun τ hτ => (indicator_of_notMem (mt hτ.mp h) _).symm)

theorem ae_continuousAt_sideFactor (s : Finset Bit) (g : Site → Rot 2) :
    ∀ᵐ σ ∂ν.toMeasure, ContinuousAt (sideFactor s g) σ := .of_forall fun _ =>
      (sideFactor_continuous s g).continuousAt

theorem continuous_reflection (j : Fin 3) (m : ℤ) : Continuous (reflection j m) :=
  continuous_pi fun x => continuous_apply (Stiffness.Markov.mirror j m x)

include hν in
theorem gate_continuousAt {s : Finset Bit} {x y : Row s} (B : Gate x y) :
    ∀ᵐ σ ∂ν.toMeasure, ContinuousAt (Recovery.Plane.Sheet.Mirror.Block.value B) σ :=
  ae_continuousAt_hit hν x (.of_forall fun _ =>
    (Complex.continuous_ofReal.comp (B.continuous_factor.comp (continuous_reflection 0 0))).continuousAt)

include hν in
theorem ae_continuousAt_shift {Y : Type*} [TopologicalSpace Y] (a : Site) {F : Config → Y}
    (hF : ∀ᵐ σ ∂ν.toMeasure, ContinuousAt F σ) :
    ∀ᵐ σ ∂ν.toMeasure, ContinuousAt (F ∘ shift a) σ := by
  have hp := Scaling.Thermal.Bond.shift_preserves hν a
  filter_upwards [hp.quasiMeasurePreserving.ae hF] with σ hs
  exact hs.comp (continuous_shift a).continuousAt

include hν in
theorem ae_continuousAt_translate (t : ℤ) {F : Config → ℂ}
    (hF : ∀ᵐ σ ∂ν.toMeasure, ContinuousAt F σ) :
    ∀ᵐ σ ∂ν.toMeasure, ContinuousAt (Recovery.Plane.Sheet.Mirror.Time.translate t F) σ :=
  ae_continuousAt_shift hν _ hF

theorem ae_continuousAt_prod {α : Type*} (s : Finset α) (F : α → Config → ℂ)
    (hF : ∀ i ∈ s, ∀ᵐ σ ∂ν.toMeasure, ContinuousAt (F i) σ) :
    ∀ᵐ σ ∂ν.toMeasure, ContinuousAt (fun τ => ∏ i ∈ s, F i τ) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ => by simpa only [Finset.prod_empty] using continuousAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    filter_upwards [hF i (Finset.mem_insert_self _ _),ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]
      with σ h₁ h₂
    exact h₁.mul h₂

include hν in
theorem ae_continuousAt_word {α : Type*} (s : Finset α) (t : α → ℤ) (F : α → Config → ℂ)
    (hF : ∀ i ∈ s, ∀ᵐ σ ∂ν.toMeasure, ContinuousAt (F i) σ) :
    ∀ᵐ σ ∂ν.toMeasure, ContinuousAt
      (fun τ => ∏ i ∈ s, Recovery.Plane.Sheet.Mirror.Time.translate (t i) (F i) τ) σ :=
  ae_continuousAt_prod s _ fun i hi => ae_continuousAt_translate hν (t i) (hF i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
