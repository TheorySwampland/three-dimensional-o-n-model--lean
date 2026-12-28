module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Posterior

/-! A single-block free reference estimate suffices for every
separated product of local errors in the true posterior experiment.
The wall comparison is applied after averaging the private letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (tile width ball center)
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L n : ℕ} {P : Sensor A c L} {ν : ProbabilityMeasure Ω}
    {ρ : Measure (Word A n)} {V S : Finset Site} {ε : ℝ}

theorem measurable_score (P : Sensor A c L) (n : ℕ) (V : Finset Site) (v : Site) :
    Measurable fun p : Word A n × Ω => (P.world V p.1).score v p.2 :=
  measurable_from_prod_countable_right fun y => ((P.world V y).managed v).1

theorem score_product (P : Sensor A c L) (n : ℕ) (V S : Finset Site) :
    Gap.Report.Test (fun p : Word A n × Ω => ∏ v ∈ S, (P.world V p.1).score v p.2) 1 := by
  refine ⟨Finset.measurable_prod _ (fun v _ => P.measurable_score n V v),fun p => ?_⟩
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ =>
    ((P.world V p.1).managed v).2 p.2

theorem product_eq [IsProbabilityMeasure ρ] (hr : P.Records ν ρ) (hV : S ⊆ V)
    (hs : (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖)) :
    (∫ p, ∏ v ∈ S, (P.world V p.1).score v p.2 ∂ρ ⊗ₘ P.posterior ν n) =
      ∫ σ, ∏ v ∈ S, |P.average n v σ| ∂ν.toMeasure := by
  rw [hr.average (P.score_product n V S)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  refine Eq.trans ?_ (P.factor n σ hs)
  exact integral_congr_ae (.of_forall fun y => Finset.prod_congr rfl fun v hv =>
    congrFun (P.world_score (hV hv) y) σ)

def Small (P : Sensor A c L) (n : ℕ) (V : Finset Site) (ε : ℝ) : Prop :=
  ∀ v ∈ V, (∫ σ, P.average n v σ ∂(Block.law (center c L v) (5 * width L)).toMeasure) ≤ ε

theorem product (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {c : Site} {L n : ℕ} {P : Sensor A c L}
      {ρ : Measure (Word A n)} [IsProbabilityMeasure ρ] {V : Finset Site},
      P.Records ν ρ → P.Small n V δ →
      ∀ S : Finset Site, S ⊆ V → (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
        (∫ p, ∏ v ∈ S, (P.world V p.1).score v p.2 ∂ρ ⊗ₘ P.posterior ν n) ≤ ε^S.card := by
  obtain ⟨C,hC,h⟩ := Block.comparison hν ht
  refine ⟨ε/C,by positivity,?_⟩
  intro A _ _ _ c L n P ρ _ V hr hl S hV hs
  rw [product_eq hr hV hs]
  have hb (v) (_ : v ∈ S) : IsBoundedObservable (P.average n v) :=
    ⟨(P.average_test n v).1,1,(P.average_test n v).2⟩
  have hd (v) (_ : v ∈ S) : DependsOn (P.average n v)
      (move (center c L v) (box (5 * width L)) : Set Site) := by
    have he : 4 * width L + L ≤ 5 * width L := by unfold width; omega
    exact (P.average_support n v).mono
      (Finset.coe_subset.mpr (Finset.map_subset_map.mpr (Critical.Cut.box_subset he)))
  refine (h L c S hs (P.average n) hb hd).trans ?_
  refine le_trans ?_ (Finset.prod_const (s := S) ε).le
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC.le
    (integral_nonneg fun _ => abs_nonneg _)) fun v hv => ?_
  simp_rw [abs_of_nonneg (P.average_nonneg n v _)]
  exact (mul_le_mul_of_nonneg_left (hl v (hV hv)) hC.le).trans_eq (mul_div_cancel₀ _ hC.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
