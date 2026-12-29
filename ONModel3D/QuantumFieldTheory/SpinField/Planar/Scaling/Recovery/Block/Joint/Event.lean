module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter.Remote

/-! # Inserting a magnetic event into a regional reading

Approximate the event indicator using the same region on each mesh.
The approximation can be multiplied into any convergent bounded
reading, even if its limit uses extra randomness on the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open Cell (information)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hS : IsRawField S) (hp : ∀ n, Measurable (π n))
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

theorem indicator_mem {A : Type*} (E : Set A) (x : A) :
    E.indicator (fun _ => (1:ℝ)) x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : x ∈ E <;> simp [h]

include hS hp hG hg ht

theorem event {U : Set (Point 2)} {E : Set Ξ}
    (he : MeasurableSet[MeasurableSpace.comap G (info U)] E) :
    ∃ W : ℕ → Ω → ℝ, (∀ n, Measurable[information (location (a n) ⁻¹' U)] (W n)) ∧
      (∀ n σ, W n σ ∈ Set.Icc (0:ℝ) 1) ∧
      Union.Extend.Match ρ (fun n ξ => W n (π n ξ)) (E.indicator (fun _ => (1:ℝ))) := by
  obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp he
  obtain ⟨W,hw,hW,hc⟩ := approximate hS hp hG hg ht
    (measurable_const.indicator hB) (indicator_mem B)
  refine ⟨W,hw,hW,?_⟩
  have eq : (G ⁻¹' B).indicator (fun _ => (1:ℝ)) =
      (B.indicator (fun _ => (1:ℝ))) ∘ G := by
    ext ξ
    by_cases h : G ξ ∈ B
    · rw [Set.indicator_of_mem (show ξ ∈ G ⁻¹' B from h),Function.comp_apply,
        Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem (show ξ ∉ G ⁻¹' B from h),Function.comp_apply,
      Set.indicator_of_notMem h]
  rw [eq]
  exact hc

theorem insert_event {U : Set (Point 2)} {E : Set Ξ} {W : ℕ → Ω → ℝ} {Y : Ξ → ℝ}
    (hw : ∀ n, Measurable (W n)) (hW : ∀ n σ, W n σ ∈ Set.Icc (0:ℝ) 1)
    (hy : Measurable Y) (hY : ∀ ξ, Y ξ ∈ Set.Icc (0:ℝ) 1)
    (hc : Tendsto (fun n => ∫ ξ, |W n (π n ξ) - Y ξ| ∂ρ) atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, Measurable[information (location (a n) ⁻¹' U)] (W n))
    (he : MeasurableSet[MeasurableSpace.comap G (info U)] E) :
    ∃ V : ℕ → Ω → ℝ, (∀ n, Measurable (V n)) ∧
      (∀ n σ, V n σ ∈ Set.Icc (0:ℝ) 1) ∧
      Tendsto (fun n => ∫ ξ, |V n (π n ξ) - E.indicator Y ξ| ∂ρ) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Measurable[information (location (a n) ⁻¹' U)] (V n) := by
  obtain ⟨Z,hz,hZ,hcZ⟩ := event hS hp hG hg ht he
  have hm (n) : Measurable (Z n) := (hz n).mono (Cell.information_le _) le_rfl
  have hmE : MeasurableSet E :=
    (MeasurableSpace.comap_mono (info_le U) |>.trans hG.comap_le) _ he
  let J := E.indicator (fun _ => (1:ℝ))
  have hj : Measurable J := measurable_const.indicator hmE
  have hv := mean_of_square (fun n => unit_memLp ((hm n).comp (hp n)) (fun _ => hZ n _))
    (unit_memLp hj (indicator_mem E)) hcZ
  have hz' (n) := Test.of_mem (ρ := ρ) ((hm n).comp (hp n)) (fun _ => hZ n _)
  have hw' (n) := Test.of_mem (ρ := ρ) ((hw n).comp (hp n)) (fun _ => hW n _)
  have hj' := Test.of_mem (ρ := ρ) hj (indicator_mem E)
  have hy' := Test.of_mem (ρ := ρ) hy hY
  refine ⟨fun n σ => Z n σ * W n σ,fun n => (hm n).mul (hw n),fun n σ =>
    ⟨mul_nonneg (hZ n σ).1 (hW n σ).1,
      (mul_le_of_le_one_right (hZ n σ).1 (hW n σ).2).trans (hZ n σ).2⟩,?_,
    hn.mono fun n h => (hz n).mul h⟩
  have ht' := hv.add hc
  rw [add_zero] at ht'
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ht'
  have hi := ((hz' n).integrable.sub hj'.integrable).abs
  have hk := ((hw' n).integrable.sub hy'.integrable).abs
  refine le_trans ?_ (integral_add hi hk).le
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hi.add hk) ?_
  refine .of_forall fun ξ => ?_
  change |Z n (π n ξ) * W n (π n ξ) - E.indicator Y ξ| ≤
    |Z n (π n ξ) - J ξ| + |W n (π n ξ) - Y ξ|
  have eq : E.indicator Y ξ = J ξ * Y ξ := by
    by_cases h : ξ ∈ E <;> simp [J,h]
  rw [eq]
  refine (abs_sub_le _ (J ξ * W n (π n ξ)) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul,abs_of_nonneg (hW n _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hW n _).2
  rw [← mul_sub,abs_mul,abs_of_nonneg (indicator_mem E ξ).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (indicator_mem E ξ).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
