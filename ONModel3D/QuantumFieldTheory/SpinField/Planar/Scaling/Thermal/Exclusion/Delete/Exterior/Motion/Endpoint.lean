module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Probe

/-! Recover the terminal plane test from fixed physical readings.
The free prediction bound keeps the lattice approximation error
uniform after pairing with a moving bounded Borel probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber band)
open Detection.Mixing (borel borel_zero bounded_square Priced)
open Detection.Positive.Cross (Frame)
open Detection.Positive.Opposite (turn)
open Stiffness.Markov (reindex reindex_symm integral_mirror_mul)
open CenterPlane (measurable_observed)
open Stress.Fixed.Construction.Displacement (coord_le)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {P : Fiber} {C : Frame P l}
  {p r : ι → ℕ} {a U : ℝ} {X : ι → Observable} {z : P.E}

/-- An external lattice reading can simultaneously approximate the
physical vector and its mixed expectation with the chosen probe. -/
def Endpoint (C : Frame P l) (p : ι → ℕ) (X : ι → Observable) (z : P.E) (a : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in l, ∃ Y : Observable,
    IsBoundedObservable Y ∧ DependsOn Y (box (2*p i) : Set Site) ∧
      dist (borel (2*p i) Y) (C.lift i z) ≤ ε ∧ |pairing (p i) (X i) Y - a| ≤ ε

theorem Endpoint.limit (h : Endpoint C p X z a) (ht : Current.BoundedTwist)
    (hr : ∀ᶠ i in l, 2 ≤ r i) (hp : ∀ᶠ i in l, 8*r i < p i)
    (hu : 0 < U) (hx : Priced l r X U) :
    Tendsto (fun i => ⟪borel (p i) (X i),C.lift i z⟫_ℝ) l (𝓝 a) := by
  obtain ⟨A,hA,h₀⟩ := hx.bound ht hr hp hu
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε/2/(A+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hx,hp,h₀,h δ hd] with i hi hi' ha hy
  obtain ⟨Y,hY,hy,hv,hw⟩ := hy
  have hs := hi.2.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega : r i ≤ p i)))
  rw [pairing_eq hi.1 hs hY hy] at hw
  rw [dist_comm,dist_eq_norm] at hv
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (b := A*δ+δ) ((abs_sub_le _ _ _).trans (add_le_add ?_ hw)) ?_
  · rw [← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul ha hv (norm_nonneg _) hA.le)
  rw [← add_one_mul,show (A+1)*δ = ε/2 from mul_div_cancel₀ _ (by positivity)]
  exact half_lt_self he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
