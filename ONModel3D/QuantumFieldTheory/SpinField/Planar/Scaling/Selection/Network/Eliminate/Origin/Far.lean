module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Strong
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.StatisticalMechanics.Stiffness.Markov.Side
import Mathlib.Tactic.Linarith

/-! A strongly convergent reading on a receding lattice layer has
its magnetic limit in the exterior of every strictly smaller ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Far

open Critical NonGaussian MeasureTheory Filter Recovery StatisticalMechanics QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_mono)
open Recovery.Plane.Transport (tendsto_iff embedded)
open Recovery.Separation.Transfer (Square)
open Recovery.Block.Unit (Moving Rectangular)
open Recovery.Block.Placement (outside)
open Letter.Packet.Field.Plane (remote remote_mem)
open Equator.Rigid (normalizedLaw)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {N : ℕ → ℕ}

/-- Locality survives strong convergence when the supporting regions
are covered by the same moving observation. -/
theorem measurable {μ : FieldLaw 2}
    (q : Recovery.Plane.Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {D : Set (Point 2)} {A : ℕ → Set Site} (hA : Moving D a A)
    (Y : Reading ρ μ π G N) (hy : ∀ᶠ i in atTop, DependsOn (Y.value i) (A i)) :
    AEStronglyMeasurable[info D] Y.magnetic μ.toMeasure := by
  let X : Field 2 → ℝ := Y.magnetic
  let H := μ.toMeasure[X | info D]
  have hx : MemLp X 2 μ.toMeasure := Lp.memLp Y.magnetic
  have hh : MemLp H 2 μ.toMeasure := hx.condExp one_le_two
  have hv (i : ℕ) : MemLp (Y.value i) 2 ν.toMeasure := by
    obtain ⟨C, hC⟩ := (Y.bounded i).2
    exact MemLp.of_bound (Y.bounded i).1.aestronglyMeasurable C
      (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hC σ)
  have hs := Block.Unit.Moving.single hν hS ha hl hn (fun i => (q.mesh i).measurable)
    (fun i => (q.mesh i).map_eq) q.field.measurable q.field.map_eq q.limit hA hx hv Y.strong.limit
  have hY : Square ρ (fun i => Y.value i ∘ π i) (H ∘ G) := by
    refine ⟨hh.comp_measurePreserving q.field, Y.strong.varying, hs.congr' ?_⟩
    filter_upwards [hy] with i hi
    have hm := Cell.measurable_local (Y.bounded i).1 hi
    have he := condExp_of_stronglyMeasurable (Cell.information_le (A i))
      hm.stronglyMeasurable ((hv i).integrable one_le_two)
    simp only [Function.comp_apply, he, H]
  let u (i : ℕ) := (Y.strong.varying i).toLp _
  let P := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ G q.field
  have hu (i : ℕ) : ⇑(u i) =ᵐ[ρ] Y.value i ∘ π i := MemLp.coeFn_toLp _
  have h₁ := (tendsto_iff hu (Lp.coeFn_compMeasurePreserving Y.magnetic q.field)).mpr Y.strong
  have h₂ := (tendsto_iff hu (embedded q.field hh.coeFn_toLp)).mpr hY
  have he : Y.magnetic = hh.toLp H := P.injective (tendsto_nhds_unique h₁ h₂)
  rw [he]
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr hh.coeFn_toLp.symm

/-- Any lattice reading depending on the stated layer becomes a
magnetic reading in the exterior of the ball of radius `R`. -/
theorem mem {Q : FieldLaw 2} {Δ c : ℝ} {h : ℕ → ℕ} {R : Spacing}
    (q : Recovery.Plane.Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (s : Letter.Packet.Field.Radial.System Q Δ)
    (ht : Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 c)) (hR : R.val < c)
    (Y : Reading ρ (normalizedLaw Q) π G N)
    (hy : ∀ᶠ i in atTop, DependsOn (Y.value i) (Stiffness.Markov.level 2 (h i : ℤ))) :
    Y.magnetic ∈ Letter.Packet.Field.Radial.exterior s 0 R := by
  obtain ⟨d, hdR, hdc⟩ := exists_between hR
  have hd : 0 < d := R.property.trans hdR
  let D := outside (fun _ => -d) (fun _ => d)
  have hD : Rectangular D := ⟨_, _, fun _ => by linarith, Or.inr rfl⟩
  have hlocal : ∀ᶠ i in atTop, DependsOn (Y.value i) (location (a i) ⁻¹' D) := by
    filter_upwards [hy, ht.eventually (lt_mem_nhds hdc)] with i hi hdi
    apply hi.mono
    intro x hx
    change x (2 : Fin 3) = (h i : ℤ) at hx
    refine ⟨2, Or.inr ?_⟩
    simpa only [location, hx, Int.cast_natCast] using hdi
  have hsub : D ⊆ remote 0 R := by
    rintro x ⟨j, hj⟩
    have hc := (norm_le_pi_norm x j).trans (Collision.norm_le_radius x)
    rw [Real.norm_eq_abs] at hc
    change R.val < Critical.Interaction.radius (x - 0)
    rw [sub_zero]
    rcases hj with hj | hj
    · change x j < -d at hj
      exact hdR.trans (lt_of_lt_of_le
        (show d < |x j| by linarith only [hj, neg_le_abs (x j)]) hc)
    · exact hdR.trans (hj.trans_le ((le_abs_self _).trans hc))
  exact (remote_mem s 0 R _).mpr
    ((measurable q hν hS ha hl hn (hD.moving ha) Y hlocal).mono (info_mono hsub))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Far
end
