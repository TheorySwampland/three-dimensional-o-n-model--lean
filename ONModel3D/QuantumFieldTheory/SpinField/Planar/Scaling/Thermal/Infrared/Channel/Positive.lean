module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Floor

/-! Positivity of the three radial tests follows from the orthogonal
projection cutoff for the centered trace on the same realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}
open Reheat.Reconstruction.Spectral
open Crossing (Sector)
open Finsupp (linearCombination)

variable {g : Sector} {c : Node →₀ ℝ}

variable (h : Dose.Leg.Geometry (Reheat.componentKernel P) Δ)
    (hv : Pair.UnitVacuum (Reheat.componentKernel P) Δ)

include h hv in
theorem evaluate (ht : 0 < t) (ht' : t < 1) (i : Node) (hi : ratio t i < 1) :
    let f := response (Reheat.componentKernel P) Δ t (ratio t i) (phase i)
    residual P Δ .singlet i = f .singlet ∧ residual P Δ .odd i = f .odd ∧
      residual P Δ .charged i = f .diagonal + f .shear := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := readings h ht ht' (phase_unit i) ⟨ratio_pos ht i,hi.le⟩
    (ratio_phase ht i) hv
  dsimp only
  simp only [Reheat.Reconstruction.Spectral.residual,ordinate,pattern_color,alternating_color,reversed_color,paired_color,
    h₀,h₁,h₂,h₃,ite_true,ite_false,reduceCtorEq,sub_zero]
  constructor
  · ring
  exact ⟨by ring,trivial⟩

theorem checked (hg : Dose.Leg.Geometry K Δ) (hu : Pair.UnitVacuum K Δ)
    (hs : Sphere.Separated K Δ) (hΔ : 1/2 ≤ Δ) (he : Floor K Δ e)
    (ht : 0 < t) (ht' : t < 1) (hi : ∀ i ∈ c.support, ratio t i < 1)
    (hc : 0 ≤ linearCombination ℝ (mode (g := g) (e := e)) c)
    (l : Label) (hl : g = .singlet → e ≤ level Δ e l) :
    0 ≤ ∑ i ∈ c.support, c i * response K Δ t (ratio t i) (phase i) l := by
  have hA := family hg hu hs hΔ he ht ht' l
  have hB := test (c := c) hl hc ht hi
  have hh := Energy.positive hg.conformal hg.bounded hA hB
  unfold Energy.sample at hh
  unfold response
  exact hh

include h hv in
theorem positive (hs : Sphere.Separated (Reheat.componentKernel P) Δ)
    (hΔ : 1/2 ≤ Δ) (he : Floor (Reheat.componentKernel P) Δ e) : PositiveAt P Δ e := by
  intro g c hc
  obtain ⟨t,ht,ht',hi⟩ := common c
  let v := fun i => response (Reheat.componentKernel P) Δ t (ratio t i) (phase i)
  have hu (l : Label) (hl : g = .singlet → e ≤ level Δ e l) :
      0 ≤ ∑ i ∈ c.support, c i * v i l :=
    checked (c := c) h hv hs hΔ he ht ht' hi hc l hl
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  cases g with
  | singlet =>
    refine (hu .singlet (fun _ => le_rfl)).trans_eq (Finset.sum_congr rfl fun i h' => ?_)
    rw [(evaluate h hv ht ht' i (hi _ h')).1]
  | odd =>
    refine (hu .odd (by simp)).trans_eq (Finset.sum_congr rfl fun i h' => ?_)
    rw [(evaluate h hv ht ht' i (hi _ h')).2.1]
  | charged =>
    refine (add_nonneg (hu .diagonal (by simp)) (hu .shear (by simp))).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i h' => ?_
    rw [(evaluate h hv ht ht' i (hi _ h')).2.2,mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
