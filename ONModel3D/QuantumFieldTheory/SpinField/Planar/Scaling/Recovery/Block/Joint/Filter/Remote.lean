module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
import Mathlib.Tactic.Choose

/-! # Products of readings on separated regions

On a coupling, assume each bounded regional reading has a limit
in mean absolute error. In an expectation with a remote reading,
replace every limit by its prediction from its own magnetic record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open NonGaussian (betaChi)
open Block.Unit (Rectangular)
open Cell (information read mean)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {D : I → Set (Point 2)} {W : I → ℕ → Ω → ℝ} {Y : I → Ξ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : ∀ i, Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hw : ∀ i n, Measurable (W i n)) (hW : ∀ i n σ, W i n σ ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i, Measurable (Y i)) (hY : ∀ i ξ, Y i ξ ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, Tendsto (fun n => ∫ ξ, |W i n (π n ξ) - Y i ξ| ∂ρ) atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, ∀ i, Measurable[information (location (a n) ⁻¹' D i)] (W i n))

include hν hS ha h hμ hd he hp hl hG hg ht hw hW hy hY hc hn

theorem weighted {E : Set (Point 2)} {U : ℕ → Ω → ℝ} {V : Ξ → ℝ}
    (hE : ∀ i, Disjoint (closure (D i)) (closure E))
    (hu : ∀ n, Measurable (U n)) (hU : ∀ n σ, U n σ ∈ Set.Icc (0:ℝ) 1)
    (hv : Measurable V) (hV : ∀ ξ, V ξ ∈ Set.Icc (0:ℝ) 1)
    (huv : Tendsto (fun n => ∫ ξ, |U n (π n ξ) - V ξ| ∂ρ) atTop (𝓝 0))
    (hU' : ∀ᶠ n in atTop, Measurable[information (location (a n) ⁻¹' E)] (U n)) :
    (∫ ξ, V ξ * ∏ i, Y i ξ ∂ρ) =
      ∫ ξ, V ξ * ∏ i, (ρ[Y i | MeasurableSpace.comap G (info (D i))]) ξ ∂ρ := by
  classical
  choose b hb using fun i => Block.generates (D i) μ
  let F n := field S z (a n)
  let R (j n : ℕ) (i : I) (σ : Ω) :=
    mean ν (b i) j (F n) (W i n) (read (b i) j (F n σ))
  let P (j : ℕ) (i : I) :=
    ρ[Y i | MeasurableSpace.comap (read (b i) j ∘ G) inferInstance]
  have hF (n) : Measurable (F n) := (lattice_scaled hS z (a n)).1
  have hR (j n i) : Measurable (R j n i) :=
    Cell.measurable_row (b i) j (hF n) _
  have h₁ (n) : Test ρ (U n ∘ π n) :=
    Test.of_mem ((hu n).comp (hp n)) (fun _ => hU n _)
  have h₂ : Test ρ V := Test.of_mem hv hV
  have h₃ (i n) : Test ρ (W i n ∘ π n) :=
    Test.of_mem ((hw i n).comp (hp n)) (fun _ => hW i n _)
  have h₄ (i) : Test ρ (Y i) := Test.of_mem (hy i) (hY i)
  have h₅ (j n i) : Test ρ (R j n i ∘ π n) := Test.of_mem ((hR j n i).comp (hp n))
    (fun _ => Cell.mean_mem ν (b i) j (F n) (hW i n) _)
  have h₆ (j i) : Test ρ (P j i) :=
    Test.conditional ((Cell.measurable_read (b i) j).comp hG).comap_le (hy i) (hY i)
  have h₇ (i) : Test ρ (ρ[Y i | MeasurableSpace.comap G (info (D i))]) :=
    Test.conditional ((MeasurableSpace.comap_mono (info_le _)).trans hG.comap_le) (hy i) (hY i)
  have hh := product (fun i n => (h₃ i n).integrable) (fun i => (h₄ i).integrable)
    (fun i n => (h₃ i n).mem) (fun i => (h₄ i).mem) hc
  have hf := Test.pair h₁ (fun n => Test.prod (fun i => h₃ i n)) h₂ (Test.prod h₄) huv hh
  have hj (j : ℕ) := Test.pair h₁ (fun n => Test.prod (h₅ j n)) h₂ (Test.prod (h₆ j))
    huv (fixed_product hS hb hp hl hG hg ht hw hW hy hY hc j)
  have hk := Test.pair (fun _ => h₂) (fun j => Test.prod (h₆ j)) h₂ (Test.prod h₇)
    (by simp) (records hG hg hb hy hY)
  refine identify hf hj hk ?_
  intro ε hε
  filter_upwards [separated hν hS ha h hμ hd he hb hE ε hε] with j hj'
  filter_upwards [hj',hn,hU'] with n h₈ h₉ h₁₀
  have eq (Z : Ω → ℝ) (hZ : Measurable Z) :
      (∫ ξ, Z (π n ξ) ∂ρ) = ∫ σ, Z σ ∂ν.toMeasure := by
    rw [← hl n]
    exact (integral_map (hp n).aemeasurable hZ.aestronglyMeasurable).symm
  have e₁ := eq (fun σ => U n σ * ∏ i, W i n σ)
    ((hu n).mul (Finset.measurable_fun_prod _ fun i _ => hw i n))
  have e₂ := eq (fun σ => U n σ * ∏ i, R j n i σ)
    ((hu n).mul (Finset.measurable_fun_prod _ fun i _ => hR j n i))
  dsimp only [Function.comp_apply]
  rw [e₁,e₂]
  exact h₈ (fun i => W i n) (U n) h₉ (fun i => hW i n) h₁₀ (hU n)

theorem remote :
    (∫ ξ, ∏ i, Y i ξ ∂ρ) =
      ∫ ξ, ∏ i, (ρ[Y i | MeasurableSpace.comap G (info (D i))]) ξ ∂ρ := by
  have hr := weighted hν hS ha h hμ hd he hp hl hG hg ht hw hW hy hY hc hn
    (E := ∅) (U := fun _ _ => (1:ℝ)) (V := fun _ => (1:ℝ))
    (fun _ => by simp) (fun _ => measurable_const) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
    measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩) (by simp)
    (.of_forall fun _ => measurable_const)
  simpa only [one_mul] using hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
