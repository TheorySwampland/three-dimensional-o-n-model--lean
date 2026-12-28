module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Rigid
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.PairMotion

/-! The passive endpoint is tested at minus the difference variable.
Reflecting a scalar cutoff changes the sign of its derivative. The
second sign from a skew linear velocity cancels this one, without
requiring the cutoff itself to be even. -/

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
open OrderedPhase.Rotation (scalarInversion hasCompactSupport_scalarInversion)

namespace Table

private theorem partial_inversion (g : RealTest) (i : Fin 3) (z : Point 2) :
    wardPartial ℝ i (scalarInversion g) z = -wardPartial ℝ i g (-z) := by
  have hd : HasFDerivAt (fun u : Point 2 => -u) (-(ContinuousLinearMap.id ℝ _)) z :=
    (hasFDerivAt_id z).neg
  have he : fderiv ℝ ⇑(scalarInversion g) z =
      (fderiv ℝ g (-z)).comp (-(ContinuousLinearMap.id ℝ _)) :=
    ((g.hasFDerivAt (-z)).comp z hd).fderiv
  rw [wardPartial_apply, wardPartial_apply, he, ContinuousLinearMap.comp_apply]
  exact map_neg _ _

private theorem partial_inversion_support (g : RealTest) (i : Fin 3)
    (hs : tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) :
    tsupport ⇑(wardPartial ℝ i (scalarInversion g)) ⊆ ringRegion := by
  have ht : tsupport ⇑(wardPartial ℝ i (scalarInversion g)) ⊆
      (fun x => -x) ⁻¹' tsupport ⇑(wardPartial ℝ i g) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage continuous_neg)
    intro x hx
    exact subset_tsupport _ (Function.mem_support.mpr (by
      have he := Function.mem_support.mp hx
      rw [partial_inversion, neg_ne_zero] at he
      exact he))
  intro x hx
  simpa only [neg_neg] using ringRegion_neg (hs (ht hx))

variable [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {V : Family (Space (magneticExtension K) Δ)}

theorem weak_finite_neg (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (hweak : WeakDivergence (magneticExtension K) Δ V)
    (g : RealTest) (hs : tsupport ⇑g ⊆ ringRegion) (b : Fin 3) :
    (∫ x, ∑ a, finite (magneticExtension K) Δ r (V a b) A B (-x) 0 *
      wardPartial ℝ a g x) = 0 := by
  have hm : tsupport ⇑(scalarInversion g) ⊆ ringRegion := by
    intro x hx
    have he : -x ∈ tsupport ⇑g := tsupport_comp_subset_preimage ⇑g continuous_neg hx
    simpa only [neg_neg] using ringRegion_neg (hs he)
  have he := weak_finite hl ha hb hr hweak (scalarInversion g) hm b
  rw [← integral_neg_eq_self _ volume] at he
  simp only [partial_inversion, neg_neg, mul_neg, Finset.sum_neg_distrib, integral_neg,
    neg_eq_zero] at he
  exact he

theorem rigid_finite_neg (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (hzero : RigidZero (magneticExtension K) Δ V)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hcut : ∀ a, tsupport ⇑(wardPartial ℝ a g) ⊆ ringRegion)
    (R : Tensor) (hR : R.transpose = -R) (u : Point 2) :
    (∫ x, ∑ a, ∑ b, finite (magneticExtension K) Δ r (V a b) A B (-x) 0 *
      (R.mulVec x b + u b) * wardPartial ℝ a g x) = 0 := by
  have he := rigid_finite hl ha hb hr hzero (scalarInversion g)
    (hasCompactSupport_scalarInversion hg)
    (fun i => partial_inversion_support g i (hcut i)) R hR (-u)
  rw [← integral_neg_eq_self _ volume] at he
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) he
  simp only [partial_inversion, neg_neg, Matrix.mulVec_neg, Pi.neg_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
