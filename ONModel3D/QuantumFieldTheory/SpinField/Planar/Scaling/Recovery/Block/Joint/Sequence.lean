module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Sequence.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Rectangle

/-! # Product replacement on separated rectangles and exteriors

A common length of the magnetic records works for all local
observables in the unit interval. The remote observation can be
an arbitrary function of the spins in a further separated set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Scaling MeasureTheory Filter
open Cell (information read mean)
open Strong.Mesh (field)
open Distance (sample)
open QFTInfra.Foundation
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}

open NonGaussian (betaChi)
open Block.Unit (Rectangular others)
open Strong.Exterior (Cylinder)
open scoped Topology

variable {I : Type} [Fintype I] {D : I → Set (Point 2)} {b : I → ℕ → Cut}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : ∀ i, Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (hb : ∀ i, Generates (D i) μ (b i))

include hν hS ha h hμ hd he hb

theorem separated {E : Set (Point 2)}
    (hE : ∀ i, Disjoint (closure (D i)) (closure E)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ (f : I → Ω → ℝ) (Y : Ω → ℝ),
      (∀ i, Measurable[information (location (a n) ⁻¹' D i)] (f i)) →
      (∀ i σ, f i σ ∈ Set.Icc (0:ℝ) 1) →
      Measurable[information (location (a n) ⁻¹' E)] Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) →
      |(∫ σ, Y σ * ∏ i, f i σ ∂ν.toMeasure) -
        ∫ σ, Y σ * ∏ i, mean ν (b i) j (field S z (a n)) (f i)
          (sample S z a (b i) j n σ) ∂ν.toMeasure| < ε := by
  have hr := Unit.disjoint_others he hE
  refine sequence_mean (A := fun n i => location (a n) ⁻¹' D i)
    (B := fun n => location (a n) ⁻¹' E)
    (T := fun n i => location (a n) ⁻¹' others D E i) hS ?_ ?_ hb ?_
    (fun i => Distance.separated hν hS ha h hμ (hd i) (hb i) (hr i)) ε hε
  · exact .of_forall fun _ i k hk _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,hx⟩)
  · exact .of_forall fun _ _ _ hx => Or.inl hx
  exact fun _ _ hf => .of_forall fun _ => Set.preimage_mono hf.2

theorem cylinder {Y : Field 2 → ℝ} (hy : Cylinder (closure (⋃ i, D i))ᶜ Y)
    (hY : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ f : I → Ω → ℝ,
      (∀ i, Measurable[information (location (a n) ⁻¹' D i)] (f i)) →
      (∀ i σ, f i σ ∈ Set.Icc (0:ℝ) 1) →
      let F := field S z (a n)
      |(∫ σ, Y (F σ) * ∏ i, f i σ ∂ν.toMeasure) -
        ∫ σ, Y (F σ) * ∏ i, mean ν (b i) j F (f i)
          (read (b i) j (F σ)) ∂ν.toMeasure| < ε := by
  obtain ⟨E,hE,hT⟩ := Union.remote hS z hy
  filter_upwards [separated hν hS ha h hμ hd he hb hE ε hε] with j hj
  filter_upwards [hj] with n hn f hf hF
  exact hn f (Y ∘ field S z (a n)) hf hF
    (Cell.measurable_local (hy.continuous.measurable.comp (lattice_scaled hS z (a n)).1)
      (hT (a n))) (fun _ => hY _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
