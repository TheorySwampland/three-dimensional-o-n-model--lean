module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeightedScore

/-! A punctured wall needs only a weak magnetic projection.
Its supporting compact set may have free edges. This suffices to
transport a label already realized strongly on the small square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window Decision Annulus)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Block.Joint (unit_memLp)
open Recovery.Smooth
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)} {hK : IsCompact K} {s t : ℝ}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {D : ι → Set Site} {X : ι → Reading} {y : Field 2 → ℝ}
    {F : Field 2 →ᵇ ℝ}
variable {R : ι → Set Site} {W : Ultrafilter ι}

theorem Near.weak (hd : Near h W j K D) (hK : IsCompact K)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (W : Filter ι) atTop)
    (ho : IsOpen V) (hv : K ⊆ V) (ha : ∀ x ∈ V, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hr : ∀ᶠ i in (W : Filter ι), table h V (j i) ⊆ R i) :
    Weak h W j t D R := by
  intro X hx hX ε hε
  obtain ⟨y,hy⟩ := sample_of_angular h hν hS hj hx
  have he := hd.regional hK hν hS hQ hj ho hv X hx (.of_forall hX) y hy
  obtain ⟨G,hG⟩ := he.score hy.1 hy.2.1 hε
  have hs : Supported h W j R (windows ha) := windows_supported hS ha hr
  refine ⟨G.pull (windows ha),hs.decision G,fun F => ?_⟩
  let T := exteriorTest G
  have ht := (hy.2.2 F.test).sub (field_limit h hν hS hj (F.test * T))
  have hb : |(∫ ω, F.test ω * y ω ∂Q.toMeasure) -
      (∫ ω, (F.test * T) ω ∂Q.toMeasure)| < ε := by
    have hm (ω) : F.test ω ∈ Set.Icc (0:ℝ) 1 := F.bound _
    have h₁ := (weighted_error hy.integrable (T.integrable _)
      F.test.continuous.measurable hm).trans_lt hG
    change |(∫ ω, F.test ω * y ω ∂Q.toMeasure) -
      (∫ ω, F.test ω * T ω ∂Q.toMeasure)| < ε
    simp_rw [mul_comm (F.test _)]
    exact h₁
  filter_upwards [ht.abs.eventually_lt_const hb] with i hi
  have h₁ := lattice_valid h hS F (j i)
  have h₂ := lattice_valid h hS (G.pull (windows ha)) (j i)
  rw [against]
  simp_rw [sub_mul]
  rw [integral_sub (((hx i).mul h₁).int _) ((h₂.mul h₁).int _)]
  simp_rw [mul_comm _ (F.lattice h (j i) _)]
  exact hi

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {A : ι → Finset Site} {P : ι → Γ → Wall.Pair} {χ : Γ}
    {L : ι → SpinConfiguration 2 → Γ} {c : Wall.Separation.Patch.Cut (W : Filter ι) A}

theorem detect (hc : Contest (W : Filter ι) P χ A)
    (hS : IsRawField S) (hχ : χ ≠ 0)
    (hl : ∀ i, Measurable (L i)) (hs : ∀ i, DependsOn (L i) (c.B i))
    (ht : Tight (W : Filter ι) L)
    (he : ∀ k, Strong h W j t c.D (entry L k))
    (hr : Weak h W j t c.H c.R) (hm : c.Measures P χ L) :
    Wall.Separation.Clear h W j (fun i => P i χ) t := by
  obtain ⟨h₀,h₁⟩ := hc.compete (ht.change hl hs c.overlap) c.layer hm.branch
  have hlw i := (hs i).mono (c.patch i)
  obtain ⟨f,hf,hgap⟩ := colour hχ
  have hx (i) : Valid (f ∘ L i) :=
    ⟨(measurable_of_countable f).comp (hl i),fun _ => hf _⟩
  have hy (i) : Valid (fun σ => f (L i σ - χ)) :=
    ⟨(measurable_of_countable (fun x => f (x - χ))).comp (hl i),fun _ => hf _⟩
  have hu := h₀.predict c.ring c.keep hl hlw hm.ordinary hf
  simp only [sub_zero] at hu
  exact Wall.Separation.Patch.clear h hS (by norm_num : (0:ℝ) < 1/2) hx
    (fun i => predictOld_valid (c.H i) (hx i)) hy (fun i σ => hgap (L i σ))
    (fun i _ _ ha => congrArg f (((hs i).mono (c.left i)) ha))
    (fun i => predictOld_on (c.H i) _) c.right (ht.code hl hS he hf)
    hr hm.left hm.right hu (h₁.predict c.ring c.keep hl hlw hm.charged hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
