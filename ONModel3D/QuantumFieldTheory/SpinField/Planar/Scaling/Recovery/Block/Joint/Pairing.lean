module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Testing the spin union against the full limiting field

If a bounded spin reading on the union converges on the coupling,
its pairing with a field test depends only on the prediction of that
test from the union. This uses strong convergence of the projected
test, with no spatial restriction on the test itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open Cell (information)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

open Union.Extend (Match)
open NonGaussian (betaChi)
open Block.Unit (Rectangular)

theorem full_read {X : Field 2 → ℝ} (hX : Measurable X) :
    Measurable[info Set.univ] X := by
  obtain ⟨I,hI,hi⟩ := Union.probes_full
  let _ := hI.to_subtype
  obtain ⟨q,hq,rfl⟩ := Union.observe hI hi hX
  let _ : MeasurableSpace (Field 2) := info Set.univ
  exact hq.comp (Measurable.of_eval fun i => Strong.Magnetic.evaluate
    i.val.property.1 i.val.property.2)

theorem Test.pull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {τ : Measure A} {κ : Measure B} {u : A → B} {X : B → ℝ}
    (hx : Test κ X) (hu : MeasurePreserving u τ κ) : Test τ (X ∘ u) :=
  ⟨hx.measurable.comp hu.measurable,hu.quasiMeasurePreserving.ae hx.mem⟩

theorem project_pair {A : Type*} {m : MeasurableSpace A} [M : MeasurableSpace A]
    {τ : Measure A} [IsProbabilityMeasure τ] {X Z : A → ℝ}
    (hm : m ≤ M) (hx : Test τ X) (hz : Test τ Z) (hmz : Measurable[m] Z) :
    (∫ x, X x * Z x ∂τ) = ∫ x, (τ[X | m]) x * Z x ∂τ := by
  have he := condExp_mul_of_stronglyMeasurable_right hmz.stronglyMeasurable
    (hx.mul hz).integrable hx.integrable
  exact (integral_condExp (μ := τ) (f := X * Z) hm).symm.trans (integral_congr_ae he)

variable {I : Type} [Fintype I] {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {D : I → Set (Point 2)} {W : ℕ → Ω → ℝ} {Y : Ξ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : ∀ i, Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

include hν hS ha h hμ hd he hp hl hG hg ht

theorem pairing (hw : ∀ n, Measurable (W n)) (hW : ∀ n σ, W n σ ∈ Set.Icc (0:ℝ) 1)
    (hy : Measurable Y) (hY : ∀ ξ, Y ξ ∈ Set.Icc (0:ℝ) 1)
    (hc : Tendsto (fun n => ∫ ξ, |W n (π n ξ) - Y ξ| ∂ρ) atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop,
      Measurable[⨆ i, information (location (a n) ⁻¹' D i)] (W n))
    {X : Field 2 → ℝ} (hx : Measurable X) (hX : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    (∫ ξ, X (G ξ) * Y ξ ∂ρ) =
      ∫ ξ, (μ.toMeasure[X | info (⋃ i, D i)]) (G ξ) * Y ξ ∂ρ := by
  obtain ⟨Z,hz,hZ,hcZ⟩ := approximate hS hp hG hg ht (full_read hx) hX
  have hm (n) : Measurable (Z n) := (hz n).mono (Cell.information_le _) le_rfl
  have hπ (n) : MeasurePreserving (π n) ρ ν.toMeasure := ⟨hp n,hl n⟩
  have hg' : MeasurePreserving G ρ μ.toMeasure := ⟨hG,hg⟩
  let A n := ⨆ i, information (location (a n) ⁻¹' D i)
  have hA (n) : A n ≤ inferInstanceAs (MeasurableSpace Ω) :=
    iSup_le fun _ => Cell.information_le _
  have hB := info_le (⋃ i, D i)
  have hi (n) := unit_memLp (τ := ν.toMeasure) (hm n) (hZ n)
  have hj := unit_memLp (τ := μ.toMeasure) hx hX
  have hs := Union.strong hν hS ha h hμ hd he hp hl hG hg ht hj hi hcZ
  have hd' := mean_of_square (fun n => (hi n).comp_measurePreserving (hπ n))
    (hj.comp_measurePreserving hg') hcZ
  have hp' := mean_of_square (f := fun n => (ν.toMeasure[Z n | A n]) ∘ π n)
    (g := (μ.toMeasure[X | info (⋃ i, D i)]) ∘ G)
    (fun n => ((hi n).condExp one_le_two).comp_measurePreserving (hπ n))
    ((hj.condExp (m := info (⋃ i, D i)) one_le_two).comp_measurePreserving hg') hs
  have hw' (n) := (Test.of_mem (ρ := ν.toMeasure) (hw n) (hW n)).pull (hπ n)
  have hy' := Test.of_mem (ρ := ρ) hy hY
  have hl' := Test.pair (fun n => (Test.of_mem (hm n) (hZ n)).pull (hπ n))
    hw' ((Test.of_mem hx hX).pull hg') hy' hd' hc
  have hr' := Test.pair (fun n => (Test.conditional (hA n) (hm n) (hZ n)).pull (hπ n))
    hw' ((Test.conditional hB hx hX).pull hg') hy' hp' hc
  refine tendsto_nhds_unique (hl'.congr' ?_) hr'
  filter_upwards [hn] with n hn'
  have eq (F : Ω → ℝ) (hF : Measurable F) :
      (∫ ξ, F (π n ξ) * W n (π n ξ) ∂ρ) = ∫ σ, F σ * W n σ ∂ν.toMeasure := by
    rw [← hl n]
    exact (integral_map (hp n).aemeasurable ((hF.mul (hw n)).aestronglyMeasurable)).symm
  have hu := Test.conditional (ρ := ν.toMeasure) (hA n) (hm n) (hZ n)
  simp only [Function.comp_apply]
  rw [eq _ (hm n),eq _ hu.measurable]
  exact project_pair (hA n) (Test.of_mem (hm n) (hZ n)) (Test.of_mem (hw n) (hW n)) hn'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
