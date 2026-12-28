module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Moving

/-! # Expanding a physical stress slot on a chosen schedule -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Polar

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Shell.Visitor (Schedule physical)
open Magnetic.Realize (Letter)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ}
    {y : Config 2 m} {x : ℕ → Fin m → Site}

abbrev family (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C) :
    Fin 2 ⊕ Tensor → PointSource n :=
  Sum.elim (PointSource.spin z n) (PointSource.stress hn hs)

theorem paired {f : Tensor → ℝ} (hf : IsLinearMap ℝ f) {A : Tensor} (ha : A.IsSymm) :
    f A = ∑ k : Fin 3 × Fin 3, (A k.1 k.2 / 2) * f (Insertion.pair k) := by
  let L := hf.mk' _
  change L A = _
  calc
    _ = L (∑ k : Fin 3 × Fin 3, (A k.1 k.2 / 2) • Insertion.pair k) := by
      rw [Insertion.sum_pair A ha]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]; rfl

theorem physical_linear (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (r : ℕ+) (η : SpinConfiguration 2) :
    IsLinearMap ℝ (fun A => physical Δ B z a r A η) := by
  constructor
  · intro A D
    simp only [physical,Stress.stress,weight_add,add_mul,Finset.sum_add_distrib,mul_add]
  · intro b A
    simp only [physical,Stress.stress,weight_smul,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring

theorem expand (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (l : Fin m → Fin 2 ⊕ Tensor) (i : Fin m) (q : Fin m → Site) (j : ℕ)
    (A : Tensor) (ha : A.IsSymm) :
    PointSource.reading ν (family hn hs) (Function.update l i (.inr A)) j q =
      ∑ k : Fin 3 × Fin 3, (A k.1 k.2 / 2) *
        PointSource.reading ν (family hn hs) (Function.update l i (.inr (Insertion.pair k))) j q := by
  let g (D : Tensor) := Transfer.group
    (fun s => (family hn hs (Function.update l i (.inr D) s)).X j) q Finset.univ
  have hg (D) : Integrable (g D) ν.toMeasure :=
    (Transfer.group_bounded (fun s =>
      (family hn hs (Function.update l i (.inr D) s)).bounded j) q Finset.univ).integrable ν
  have hh (η) : IsLinearMap ℝ (fun D => g D η) := by
    let ξ := QFTInfra.LatticeMaximalCorrelation.translate (q i) η
    let e := Transfer.group (fun s => (family hn hs (l s)).X j) q (Finset.univ.erase i) η
    have he (D) : g D η = physical Δ B z (mesh (n j)) (R j) D ξ * e := by
      unfold g e Transfer.group
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun s h => ?_)
      rw [Function.update_of_ne (Finset.mem_erase.mp h).1]
    simp_rw [he]
    constructor
    · intro U V
      rw [(physical_linear Δ B z (mesh (n j)) (R j) ξ).map_add,add_mul]
    intro b U
    rw [(physical_linear Δ B z (mesh (n j)) (R j) ξ).map_smul,smul_mul_assoc]
  change (∫ η, g A η ∂ν.toMeasure) = ∑ k : Fin 3 × Fin 3,
    (A k.1 k.2 / 2) * ∫ η, g (Insertion.pair k) η ∂ν.toMeasure
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => (hg (Insertion.pair k)).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun η => paired (hh η) ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Polar
end
