module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Products of reference densities in os/vector/bridge.md, lines 21–34,
61 and 97–118. A density identified on continuous tests passes to the
two- and three-layer products without assuming its continuity. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X} {q : X → ℝ}

theorem integrable_pair_density (hq : Integrable q m) :
    Integrable (fun z : X × X => q z.1 * q z.2) (m.prod m) :=
  hq.mul_prod hq

theorem integrable_triple_density (hq : Integrable q m) :
    Integrable (fun z : X × X × X => q z.1 * q z.2.1 * q z.2.2) (m.prod (m.prod m)) := by
  simp only [mul_assoc]
  exact hq.mul_prod (integrable_pair_density hq)

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [IsFiniteMeasure m] [IsFiniteMeasure ν]

theorem integral_product_density {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {n κ : Measure Y} [IsFiniteMeasure n] [IsFiniteMeasure κ] {p : Y → ℝ}
    (hq : Integrable q m) (hp : Integrable p n)
    (he : ∀ F : C(X,ℝ), (∫ x, F x ∂ν) = ∫ x, F x * q x ∂m)
    (he' : ∀ G : C(Y,ℝ), (∫ y, G y ∂κ) = ∫ y, G y * p y ∂n)
    (F : C(X × Y,ℝ)) :
    (∫ z, F z ∂ν.prod κ) = ∫ z, F z * (q z.1 * p z.2) ∂m.prod n := by
  let G : C(X,ℝ) := ⟨fun x => ∫ y, F (x,y) ∂κ,
    continuousOn_univ.mp (continuousOn_integral_of_compact_support
      (f := fun x y => F (x,y)) isCompact_univ F.continuous.continuousOn
      (fun _ y _ hy => (hy (Set.mem_univ y)).elim))⟩
  have hi : Integrable (fun z : X × Y => F z * (q z.1 * p z.2)) (m.prod n) :=
    (hq.mul_prod hp).bdd_mul F.continuous.aestronglyMeasurable (ae_of_all _ F.norm_coe_le_norm)
  rw [integral_prod _ (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_prod _ hi]
  refine (he G).trans (integral_congr_ae ?_)
  filter_upwards with x
  let H : C(Y,ℝ) := ⟨fun y => F (x,y), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  change (∫ y, H y ∂κ) * q x = _
  rw [he' H, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [H, ContinuousMap.coe_mk]; ac_rfl)

theorem integral_pair_density (hq : Integrable q m)
    (he : ∀ F : C(X,ℝ), (∫ x, F x ∂ν) = ∫ x, F x * q x ∂m)
    (F : C(X × X,ℝ)) :
    (∫ z, F z ∂ν.prod ν) = ∫ z, F z * (q z.1 * q z.2) ∂m.prod m :=
  integral_product_density hq hq he he F

theorem integral_triple_density (hq : Integrable q m)
    (he : ∀ F : C(X,ℝ), (∫ x, F x ∂ν) = ∫ x, F x * q x ∂m)
    (F : C(X × X × X,ℝ)) :
    (∫ z, F z ∂ν.prod (ν.prod ν)) =
      ∫ z, F z * (q z.1 * q z.2.1 * q z.2.2) ∂m.prod (m.prod m) := by
  simp only [mul_assoc]
  exact integral_product_density hq (integrable_pair_density hq) he (integral_pair_density hq he) F

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
