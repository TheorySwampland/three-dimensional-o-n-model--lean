module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Displace
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Independence of the choice of representatives at a moving
temperature. The dyadic indices need not be injective. A further
extraction lets the temperature be regarded as a function of the
dyadic scale during the comparison. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Stress (position)
open Stress.Fixed.Construction.Magnetic (dyadic_subsequence lift_of_ratio)
open Harmonic.Magnetic (mesh)
open Harmonic.Spatial (Lift)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {z : UnitFn}
    {a : ℕ → Spacing} {β : ℕ → ℝ} {n : ℕ} {x x' : ℕ → Fin n → Site} {y : Config 2 n}

theorem dyadic (hz : SeparatedBound ν z) (hb : ∀ᶠ k in atTop, β k ∈ Set.Ioc 0 betaChi)
    (l : Fin n → Fin 2) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (hi : Function.Injective y)
    (hx : Lift atTop v x y) (hx' : Lift atTop v x' y) :
    Tendsto (fun k => (z (mesh (v k))).val ^ n * spinMoment (XY.freeState (β k)) l (x k) -
      (z (mesh (v k))).val ^ n * spinMoment (XY.freeState (β k)) l (x' k)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨φ,hφ,hvφ⟩ := strictMono_subseq_of_tendsto_atTop (hv.comp hu)
  let k := u ∘ φ
  have hk : Tendsto k atTop atTop := hu.comp hφ.tendsto_atTop
  have hi' : Function.Injective (v ∘ k) := hvφ.injective
  let base : Set.Ioc (0 : ℝ) betaChi := ⟨betaChi, NonGaussian.Threshold.betaChi_pos, le_rfl⟩
  let b (i : ℕ) : Set.Ioc (0 : ℝ) betaChi :=
    if h : β (k i) ∈ Set.Ioc 0 betaChi then ⟨β (k i), h⟩ else base
  let w := Function.extend (v ∘ k) b (fun _ => base)
  have hw : ∀ᶠ j in atTop, (w j).val ∈ Set.Ioc 0 betaChi :=
    Eventually.of_forall fun j => (w j).property
  have hl : Lift atTop (v ∘ k) (x ∘ k) y := fun i => (hx i).comp hk
  have hr : Lift atTop (v ∘ k) (x' ∘ k) y := fun i => (hx' i).comp hk
  let F (j : ℕ) := reading (XY.freeState (w j).val) (z (mesh j)).val l
  have hm : Spot.Motion.{0} F := motion (β := fun j => (w j).val) hz hw l
  have ht := Spot.Motion.rigid (F := F) hm
    (show Tendsto (v ∘ k) atTop atTop from hv.comp hk) hi hl hr
  refine ⟨φ, ht.congr' ?_⟩
  filter_upwards [hk.eventually hb] with i hi
  have he : (w ((v ∘ k) i)).val = β (k i) := by
    simp only [w, hi'.extend_apply, b, dite_eq_left hi]
  unfold F
  rw [he, reading_eq, reading_eq]
  rfl

/-- Change back to the original positive spacings in the same critical
probe unit. The spin law stays at its actual temperature throughout. -/
theorem rigid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : ∀ᶠ k in atTop, β k ∈ Set.Ioc 0 betaChi)
    (l : Fin n → Fin 2) (hi : Function.Injective y) (ha : Vanishing a)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y))
    (hx' : Tendsto (fun k => position (a k) ∘ x' k) atTop (𝓝 y)) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l (x k) -
      (probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l (x' k))
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  have hau : Vanishing (a ∘ u) := ha.comp hu
  obtain ⟨φ, v, r, hφ, hv, hr, ht⟩ := dyadic_subsequence hau
  have huφ : Tendsto (u ∘ φ) atTop atTop := hu.comp hφ.tendsto_atTop
  have hdy : Function.Injective (fun i => r • y i) := fun i j hij =>
    hi (smul_right_injective _ hr.ne' hij)
  have hl := lift_of_ratio (a := a ∘ (u ∘ φ)) (x := x ∘ (u ∘ φ)) ht (hx.comp huφ)
  have hl' := lift_of_ratio (a := a ∘ (u ∘ φ)) (x := x' ∘ (u ∘ φ)) ht (hx'.comp huφ)
  have hdiff := dyadic (β := β ∘ (u ∘ φ)) (Equator.Magnetic.probe_separated hν hS hp)
    (huφ.eventually hb) l hv hdy hl hl'
  obtain ⟨ψ, ρ, hψ, hρ, _⟩ := probe_extract hν hS hp (hau.subseq hφ)
  have hc := Equator.Magnetic.ratio hν hS hp ((hau.subseq hφ).subseq hψ) hρ.1
    (b := (mesh ∘ v) ∘ ψ) ((Harmonic.Magnetic.vanishing hv).subseq hψ) hr
    (ht.comp hψ.tendsto_atTop)
  have hm := (hc.pow n).mul (hdiff.comp hψ.tendsto_atTop)
  rw [mul_zero] at hm
  refine ⟨φ ∘ ψ, hm.congr fun k => ?_⟩
  have hne : (probeUnit ν S p (mesh (v (ψ k)))).val ^ n ≠ 0 :=
    pow_ne_zero _ (probeUnit ν S p (mesh (v (ψ k)))).property.ne'
  simp only [Function.comp_apply, div_pow, mul_sub, ← mul_assoc, div_mul_cancel₀ _ hne]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
