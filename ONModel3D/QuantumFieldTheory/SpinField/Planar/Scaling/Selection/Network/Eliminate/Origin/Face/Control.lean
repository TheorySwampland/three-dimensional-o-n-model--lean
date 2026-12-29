module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Physical

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Filter MeasureTheory Critical NonGaussian StatisticalMechanics
open Stiffness.Markov (reindex level reindex_symm)
open Recovery.Plane (Realization face face_le)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Embedding (lattice lattice_real realVector)
open Letter.Packet.Field.Plane (zeroRecord)
open Outside (turn turn_level)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {τ : Field 2 → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {N h : ℕ → ℕ}

open Stress.Fixed (Observable IsBoundedObservable)
open Equator.Rigid (normalizedLaw)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (family)
open Letter.Packet.Field.Radial (System interior inward)
open Recovery.Layer.Match.Sphere (unit)
open scoped InnerProductSpace ComplexInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {R : Spacing} {U : Ultrafilter ℕ}
    {P : interior Q 0 unit} {Z : ℕ → Observable}

/-- A genuine magnetic image of the reindexed mirror projections
is bounded by the propagated radial state. -/
theorem control (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S z (a i)))
    (hτ : MeasurePreserving τ (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (q' : Realization ρ ν.toMeasure (normalizedLaw Q)
      (fun i => reindex (turn (h i)).symm ∘ π i) (τ ∘ G) (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (s : System Q Δ) (ht : Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 c))
    (hr : 1 ≤ R.val) (hR : R.val < c) (hh : ∀ᶠ i in atTop, N i < h i)
    (hu : (U : Filter ℕ) ≤ atTop) (hZ : ∀ i, IsBoundedObservable (Z i))
    (hP : Presents ν Z ρ π G N U P) {v : Ultra.sections (family ν)}
    (hv : ∀ᶠ i in U, ⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
      (ν.toMeasure[Z i ∘ reindex (turn (h i)) | face] σ : ℂ))
    {x : Recovery.Plane.space (normalizedLaw Q)}
    (hx : Ultra.vector U (lattice q' x) = Ultra.vector U v) :
    ‖Ultra.vector U v‖ ≤ ‖step Q Δ R.val⁻¹ (inward s 0 unit P)‖ := by
  rw [← hx,← Recovery.Plane.Embedding.whole_apply q' hν hS ha hl hn hu,
    LinearIsometry.norm_map]
  apply norm_of_bounded (norm_nonneg _)
  intro y hy C hc hb
  obtain ⟨Y,hY,hs,he⟩ := tested q hτ q' hν hS ha hl hn hh y hy hc hb
  have ho := Far.mem q hν hS ha hl hn s ht hR Y (.of_forall hs)
  have hp := hP Y
  have hm := Ultra.inner_vector U v (lattice q' (realVector y hy))
  rw [← hx,Recovery.Plane.Embedding.inner_lattice q' hν hS ha hl hn hu] at hm
  have h' : ⟪x,realVector y hy⟫ = (⟪P.val,Y.magnetic⟫_ℝ : ℂ) := by
    refine tendsto_nhds_unique hm
      (((Complex.continuous_ofReal.tendsto _).comp hp).congr' ?_)
    filter_upwards [hv] with i hi
    exact (Face.inner hν (hZ i) (Y.bounded i) (hs i) hi (he i)).symm
  rw [h',Complex.ofReal_im,Complex.ofReal_re,← hY]
  exact ⟨rfl,hP.cost s hr Y ho hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
end
