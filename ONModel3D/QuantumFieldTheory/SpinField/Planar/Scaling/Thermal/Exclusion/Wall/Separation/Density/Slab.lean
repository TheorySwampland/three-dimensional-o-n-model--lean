module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Unrestricted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Passage

/-! The law of the positive pair on a finite slab is uniformly
absolutely continuous in the limit. Only the translated pairs are
tested against a transverse separating mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (reflected free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {P : ι → Pair} {D : ι → Set Site}
    {B C : ℝ} {i k : Fin 3} {a b d e : ι → ℤ} {q : ℕ}

def Side (k : Fin 3) (D : Set Site) (Z : Reading) (B : ℝ) : Prop :=
  ∃ c : ℤ, D ⊆ lower k c ∧ Local (upper k c) Z ∧
    pair (freeState betaChi) k c Z Z ≤ B

def Distant (k : Fin 3) (D : Set Site) (p : Pair) (n q : ℕ) (B : ℝ) : Prop :=
  ∀ s t, q*n ≤ s → s ≤ q*n+4*n → q*n ≤ t → t ≤ q*n+4*n →
    Side k D (push k s p.Y * push k t p.X) B

def Space (i : Fin 3) (a b d e : ℤ) (n : ℕ) (C : ℝ) (p : Pair) : Prop :=
  Gaps (freeState betaChi) i a b d e n C p.Y p.X

private theorem side_square {D : Set Site} {Z A : Reading}
    (hz : Side k D Z B) (hd : D.Finite) (ha : Valid A) (hs : DependsOn A D) :
    (raw (freeState betaChi) A Z)^2 ≤ (∫ σ, A σ ∂vacuum)*B := by
  obtain ⟨c,h₁,h₂,h₃⟩ := hz
  have hu := (reflected free_at_chi).1
  have hm : IsBoundedObservable A := ⟨ha.1,1,ha.abs⟩
  have hX : Local (lower k c) A := ⟨hm,D,hd,h₁,hs⟩
  refine (pair_sq_le hu (le_refl c) hX h₂).trans ?_
  refine mul_le_mul ?_ h₃ (h₂.nonneg hu le_rfl) (integral_nonneg fun σ => (ha.2 σ).1)
  exact integral_mono ((hm.mul (bounded_flip hm k c)).integrable (freeState betaChi))
    (ha.int vacuum) fun σ => mul_le_of_le_one_right (ha.2 σ).1 (ha.2 _).2

theorem dominates (hik : i ≠ k) (hn : Tendsto n l atTop) (hC : 0 < C)
    (hg : ∀ᶠ j in l, Space i (a j) (b j) (d j) (e j) (n j) C (P j))
    (hs : ∀ᶠ j in l, (D j).Finite ∧ D j ⊆ upper i (b j) ∩ lower i (d j))
    (hd : ∀ᶠ j in l, Distant k (D j) (P j) (n j) q B) :
    Dominates l D (fun _ => vacuum) (fun j => (fieldMeasure (P j)).toMeasure) := by
  apply Dominates.of_limits hn
  intro U hU A hA hD h₀
  let μ := freeState betaChi
  have hp : ∀ᶠ j in (U : Filter ι), Panel i (b j) (d j) (A j) := by
    filter_upwards [hs.filter_mono hU] with j hj
    exact ⟨⟨⟨(hA j).1,1,(hA j).abs⟩,D j,hj.1,hj.2,hD j⟩,(hA j).abs⟩
  have hv : Tendsto (fun j => raw μ ((P j).Y) (A j * (⇑(P j).X * (1 : Reading))))
      (U : Filter ι) (𝓝 0) := by
    refine unrestricted (q := q) (X := fun j => (P j).Y) (Y := fun j => (P j).X)
      (W := fun _ => 1) (reflected free_at_chi).1 hik (hn.mono_left hU) hC
      (hg.filter_mono hU) hp
      (.of_forall fun _ => ⟨measurable_const,fun _ _ _ => rfl,fun _ => by simp⟩) ?_
    intro s t hst htt
    have he := (h₀.mul_const B).sqrt
    rw [zero_mul,Real.sqrt_zero] at he
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hs.filter_mono hU,hd.filter_mono hU,hst,htt] with j hj he' hsj htj
    have hle := side_square (he' (s j) (t j) hsj.1 hsj.2 htj.1 htj.2) hj.1 (hA j) (hD j)
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [moved,mul_one]
    refine le_trans (le_of_eq (congrArg (· ^ 2) ?_)) hle
    exact integral_congr_ae (.of_forall fun σ => by simp only [Pi.mul_apply]; ring)
  refine hv.congr fun j => ?_
  change _ = ∫ σ, A j σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal ((P j).source σ))
  rw [integral_withDensity_eq_integral_toReal_smul (P j).source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal ((P j).source_nonneg σ),smul_eq_mul]
  simp only [Pair.source,Pi.mul_apply,Pi.one_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
