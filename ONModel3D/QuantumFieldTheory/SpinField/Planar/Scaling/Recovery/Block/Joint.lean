module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Intersection

/-! # Conditional factorization for regional spin readings

On a coupling with a common limiting field, suppose that the local
readings converge in mean absolute error. Conditioning their product
on the entire field leaves one local magnetic prediction per region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open NonGaussian (betaChi)
open Block.Unit (Rectangular)
open Cell (information)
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


theorem factorization :
    ρ[fun ξ => ∏ i, Y i ξ | MeasurableSpace.comap G inferInstance] =ᵐ[ρ]
      fun ξ => ∏ i, (ρ[Y i | MeasurableSpace.comap G (info (D i))]) ξ := by
  let L n σ := ∏ i, W i n σ
  let P ξ := ∏ i, Y i ξ
  have hm (n) : Measurable (L n) :=
    Finset.measurable_fun_prod _ fun i _ => hw i n
  have hL (n σ) : L n σ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun i _ => (hW i n σ).1,
      Finset.prod_le_one₀ (fun i _ => (hW i n σ).1) fun i _ => (hW i n σ).2⟩
  have hm' : Measurable P := Finset.measurable_fun_prod _ fun i _ => hy i
  have hP (ξ) : P ξ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun i _ => (hY i ξ).1,
      Finset.prod_le_one₀ (fun i _ => (hY i ξ).1) fun i _ => (hY i ξ).2⟩
  have hv (i n) := Test.of_mem (ρ := ρ) ((hw i n).comp (hp n)) (fun _ => hW i n _)
  have hu (i) := Test.of_mem (ρ := ρ) (hy i) (hY i)
  have hP' := product (fun i n => (hv i n).integrable) (fun i => (hu i).integrable)
    (fun i n => (hv i n).mem) (fun i => (hu i).mem) hc
  have hn' : ∀ᶠ n in atTop,
      Measurable[⨆ i, information (location (a n) ⁻¹' D i)] (L n) := by
    filter_upwards [hn] with n hj
    exact Finset.measurable_fun_prod _ fun i _ =>
      (hj i).mono (le_iSup (fun j => information (location (a n) ⁻¹' D j)) i) le_rfl
  refine (field_projection (U := ⋃ i, D i) hG hg hm' hP ?_).trans
    (regional hν hS ha h hμ hd he hp hl hG hg ht hw hW hy hY hc hn)
  exact fun _ hx hX =>
    pairing hν hS ha h hμ hd he hp hl hG hg ht hm hL hm' hP hP' hn' hx hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
