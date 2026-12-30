module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Extract
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exterior prediction with vanishing error recovers the variable
on the coupled exterior. Only a fixed amount of tail control is used
before the physical ultrafilter limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time.Light
open Equator.Plane (place)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (pull pull_ae pull_mem distance_pull)
open Recovery.Plane.Hole.Extract (cofinal_rows)
open Recovery.Plane.Transport
open UniqueCFT.Entropy.Kosaki (projection_best)
open Recovery.Separation.Transfer (Square)
open scoped Topology


variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

/-- A fixed accuracy determines how late the temperature row must be. -/
def Truncates (β : ℕ → Band) (U : Ultrafilter ℕ) (A : ℕ → Finset Sweep.Site) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in U, Tail (β i) (A i) ε

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {F : ℕ → Config → Field 2} (r : Realization ρ b μ π G F)

theorem localization (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (x : Lp ℝ 2 μ.toMeasure) (d : ℕ → Reading)
    (A : ℕ → Finset Sweep.Site) (X : ℕ → Set Site)
    (hX : ∀ i j, j ∉ A i → place j ∈ X i)
    (hr : Square ρ (fun i ξ => (d i).value (π i ξ)) (⇑x ∘ G))
    (ht : Truncates b U A) (hp : ∀ δ > 0, ∀ᶠ p in V, Predict (b p.1) (d p.1) (A p.1) p δ) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ ((Recovery.Cell.information (X i)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 (embed r.field x)) := by
  let P i := record ρ (pulled_le (r.mesh i) (Recovery.Cell.information_le (X i)))
  let u := embed r.field x
  refine ⟨fun i => (P i).starProjection u, fun i => (P i).starProjection_apply_mem u, ?_⟩
  have hx := ((tendsto_iff (fun i => pull_ae (r.mesh i) (d i))
    (Lp.coeFn_compMeasurePreserving x r.field)).mpr hr).mono_left hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε / 4) ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [cofinal_rows hv (hp δ hδ), ht ((δ / 32) ^ 2) (by positivity),
    Metric.tendsto_nhds.mp hx _ (half_pos hε)] with i hi ht' hi'
  have hrow : ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ k₀ : ℕ, ∃ k ≥ k₀, Predict (b i) (d i) (A i) (i,n,k) δ := by
    intro n₀
    obtain ⟨n, hn, hk⟩ := frequently_atTop.mp hi n₀
    exact ⟨n, hn, frequently_atTop.mp hk⟩
  obtain ⟨t, hs, he⟩ := outside (b i) i (A i) (d i) hδ ht' hrow
  have hm : pull (r.mesh i) t ∈ P i :=
    pull_mem _ _ _ fun j hj => hX i _ (hs j hj)
  refine (projection_best u hm).trans_lt
    ((dist_triangle _ (pull (r.mesh i) (d i)) u).trans_lt
      ((add_lt_add ?_ hi').trans_eq (add_halves ε)))
  rw [dist_comm, distance_pull]
  refine lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le (he.trans_lt ?_)
  unfold δ
  nlinarith only [sq_pos_of_pos hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer
end
