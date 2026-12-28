module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Identity

/-! The weak divergence and zero rigid charge identities survive
smearing the exterior magnetic legs. They hold exactly at each fixed
width in the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space magnify continuous_magnify magnify_injective)
open Stress.Geometry

variable {ι κ : Type} {G : ScalarStressKernel 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing} {n : ℕ}
    {a : Block} {A : Table ι} {B : Table κ}

open Insertion.Radial.Mirror (WeakDivergence RigidZero)
open Stress.Visible.Spin (Family)

namespace Table

variable [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {V : Family (Space (magneticExtension K) Δ)}

theorem weak_finite (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (hweak : WeakDivergence (magneticExtension K) Δ V)
    (g : RealTest) (hs : tsupport ⇑g ⊆ ringRegion) (b : Fin 3) :
    (∫ x, ∑ a, finite (magneticExtension K) Δ r (V a b) A B x 0 *
      wardPartial ℝ a g x) = 0 := by
  let α := fun a : Fin 3 => ⇑(wardPartial ℝ a g)
  have hh (k : ι × κ) (y : Config 2 ((sources Δ r A B).term k).n)
      (hy : y ∈ ((sources Δ r A B).term k).region) :
      (∫ x, ∑ a, α a x * Expansion.measure (magneticExtension K) Δ
        ((sources Δ r A B).term k).l 32 x y (V a b)) = 0 := by
    have he := hweak ((sources Δ r A B).term k).l y (sources_distinct ha hb Δ hr k hy)
      g (ring_compact hs) 32 (by norm_num)
      (fun _ hx => sources_far ha hb Δ hr k hy (hs hx)) b
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) he
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    (finite_sum_zero hl ha hb hr α (fun a => V a b) (fun a => (wardPartial ℝ a g).continuous)
      (fun i => (partial_support g i).trans hs) hh)
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem rigid_finite (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (hzero : RigidZero (magneticExtension K) Δ V)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hcut : ∀ a, tsupport ⇑(wardPartial ℝ a g) ⊆ ringRegion)
    (R : Tensor) (hR : R.transpose = -R) (u : Point 2) :
    (∫ x, ∑ a, ∑ b, finite (magneticExtension K) Δ r (V a b) A B x 0 *
      (R.mulVec x b + u b) * wardPartial ℝ a g x) = 0 := by
  let α := fun i : Fin 3 × Fin 3 => fun x =>
    (R.mulVec x i.2 + u i.2) * wardPartial ℝ i.1 g x
  have hα (i : Fin 3 × Fin 3) : Continuous (α i) :=
    (((continuous_apply i.2).comp
      (continuous_const.matrix_mulVec continuous_id)).add continuous_const).mul
        (wardPartial ℝ i.1 g).continuous
  have hs (i : Fin 3 × Fin 3) : tsupport (α i) ⊆ ringRegion :=
    (tsupport_mul_subset_right (f := fun x => R.mulVec x i.2 + u i.2)
      (g := ⇑(wardPartial ℝ i.1 g))).trans (hcut i.1)
  have hh (k : ι × κ) (y : Config 2 ((sources Δ r A B).term k).n)
      (hy : y ∈ ((sources Δ r A B).term k).region) :
      (∫ x, ∑ i, α i x * Expansion.measure (magneticExtension K) Δ
        ((sources Δ r A B).term k).l 32 x y (V i.1 i.2)) = 0 := by
    have ho := sources_onRing ha hb Δ hr k
    have he := hzero ((sources Δ r A B).term k).l y (ho.distinct y hy)
      g hg (fun i => ring_stationary g hcut (ho.off hy i)) R hR u 32 (by norm_num)
      (fun _ i hi => ho.far y hy _ (hcut i (subset_tsupport _ (Function.mem_support.mpr hi))))
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) he
    simp only [Fintype.sum_prod_type, α]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    (finite_sum_zero hl ha hb hr α (fun i => V i.1 i.2) hα hs hh)
  simp only [Fintype.sum_prod_type, α]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
