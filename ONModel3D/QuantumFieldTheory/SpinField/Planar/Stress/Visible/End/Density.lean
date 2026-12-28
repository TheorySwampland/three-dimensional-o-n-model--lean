module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Weight

/-! Absolute integrability on the annulus, before exchanging the
stress position with the physical magnetic windows. Only continuity
of the scalar cutoff is used. -/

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

open Insertion.Radial (Good state_smooth external scale_smooth exterior_ne inv_continuousAt)

theorem measure_continuousAt (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {y : Config 2 n} (hy : Function.Injective y)
    (hfar : ∀ i, 1 < radius (magnify 32 (x,y) i)) (v : Space G Δ) :
    ContinuousAt (fun p : Point 2 × Config 2 n =>
      Expansion.measure G Δ l 32 p.1 p.2 v) (x,y) := by
  have hi : ContinuousAt (fun z : Config 2 n => inversion ∘ z) (magnify 32 (x,y)) :=
    continuousAt_pi.mpr fun i =>
      (inv_continuousAt (exterior_ne hfar i)).comp (f := fun z : Config 2 n => z i)
        (continuous_apply i).continuousAt
  have hg : Good (inversion ∘ magnify 32 (x,y)) :=
    (external l (magnify_injective (p := (x,y)) (by norm_num : (0:ℝ) < 32) hy) hfar).good
  have ho : ContinuousAt (outerState G Δ l) (magnify 32 (x,y)) :=
    ((scale_smooth hg Δ Finset.univ).continuousAt.comp hi).smul
      ((state_smooth hc l hg).continuousAt.comp hi)
  simp only [Expansion.measure, innerSL_apply_apply, real_inner_smul_left]
  exact continuousAt_const.mul
    ((ho.comp (continuous_magnify _).continuousAt).inner continuousAt_const)

namespace Block

variable {α : Point 2 → ℝ}

/-- A block with all its slots outside the separating sphere for every
point of the open annulus. -/
structure OnRing (a : Block) : Prop where
  compact : a.compact
  distinct : ∀ y ∈ a.region, Function.Injective y
  far : ∀ y ∈ a.region, ∀ x ∈ Table.ringRegion, ∀ i, 1 < radius (magnify 32 (x,y) i)

theorem OnRing.position_integrable (ha : a.OnRing) (hc : G.IsConformal (fun _ => Δ))
    (hα : Continuous α) (hs : tsupport α ⊆ Table.ringRegion)
    {y : Config 2 a.n} (hy : y ∈ a.region) (v : Space G Δ) :
    Integrable (fun x => α x * Expansion.measure G Δ a.l 32 x y v) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_)
    (Table.ring_compact hs).mul_right
  intro x hx
  have h : x ∈ Table.ringRegion := hs (tsupport_mul_subset_left hx)
  have hm := measure_continuousAt hc a.l (ha.distinct y hy) (ha.far y hy x h) v
  exact hα.continuousAt.mul (hm.comp (f := fun z : Point 2 => (z,y)) (by fun_prop))

theorem OnRing.window_integrable (ha : a.OnRing) (hc : G.IsConformal (fun _ => Δ))
    (hx : x ∈ Table.ringRegion) (v : Space G Δ) :
    Integrable (fun y => a.weight y * Expansion.measure G Δ a.l 32 x y v) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_)
    (compact_weight ha.compact).mul_right
  intro y hy
  have h : y ∈ a.region := support_weight ha.compact (tsupport_mul_subset_left hy)
  have hm := measure_continuousAt hc a.l (ha.distinct y h) (ha.far y h x hx) v
  exact a.continuous_weight.continuousAt.mul
    (hm.comp (f := fun z : Config 2 a.n => (x,z)) (by fun_prop))

theorem OnRing.joint_integrable (ha : a.OnRing) (hc : G.IsConformal (fun _ => Δ))
    (hα : Continuous α) (hs : tsupport α ⊆ Table.ringRegion) (v : Space G Δ) :
    Integrable (fun p : Point 2 × Config 2 a.n => α p.1 *
      (a.weight p.2 * Expansion.measure G Δ a.l 32 p.1 p.2 v)) := by
  let F := fun p : Point 2 × Config 2 a.n => α p.1 *
    (a.weight p.2 * Expansion.measure G Δ a.l 32 p.1 p.2 v)
  have hk : IsCompact (tsupport α ×ˢ a.region) :=
    (Table.ring_compact hs).prod (compact_region ha.compact)
  have hsub : tsupport F ⊆ tsupport α ×ˢ a.region := by
    refine closure_minimal ?_ hk.isClosed
    intro p hp
    have hn := Function.mem_support.mp hp
    exact ⟨subset_tsupport α (left_ne_zero_of_mul hn),
      support_weight ha.compact (subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hn)))⟩
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_)
    (hk.of_isClosed_subset (isClosed_tsupport F) hsub)
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy⟩ := hsub hp
  exact (hα.comp continuous_fst).continuousAt.mul
    ((a.continuous_weight.comp continuous_snd).continuousAt.mul
      (measure_continuousAt hc a.l (ha.distinct y hy) (ha.far y hy x (hs hx)) v))

end Block

theorem Table.sources_onRing (ha : A.valid) (hb : B.valid) (Δ : ℝ)
    (hr : r.val ≤ 1/32) (k : ι × κ) : ((Table.sources Δ r A B).term k).OnRing :=
  ⟨(Table.sources_region ha hb Δ hr k).compact, fun _ h => Table.sources_distinct ha hb Δ hr k h,
    fun _ hy _ hx => Table.sources_far ha hb Δ hr k hy hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
