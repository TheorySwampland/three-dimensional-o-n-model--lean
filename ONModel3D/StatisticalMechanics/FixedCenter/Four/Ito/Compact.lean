module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Regular
import Mathlib.Tactic

/-! A sufficient condition for uniform regularity. The compact support
condition concerns just the two original functions on the closed time slab.
Spatial and temporal derivatives inherit this support, even at its endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Elliptic Set

variable {ι Θ : Type} [Fintype ι] [DecidableEq ι] {b : ℝ}

abbrev Domain (Θ ι : Type) (b : ℝ) := Θ × ↥(slab b) × State ι

def Joint [TopologicalSpace Θ] (b : ℝ) (g : Θ → Scalar ι) :=
  Continuous (fun p : Domain Θ ι b => g p.1 p.2.1.val p.2.2)

structure CompactFamily [TopologicalSpace Θ] (b : ℝ)
    (a : Θ → Scalar ι) (Z : Θ → Vector ι) : Prop where
  space : ∀ θ s, s ∈ slab b → ContDiff ℝ 2 (a θ s)
  field : ∀ θ s, s ∈ slab b → ∀ i, ContDiff ℝ 1 (component (Z θ) i s)
  temporal : ∀ θ s, s ∈ slab b → ∀ x, DifferentiableAt ℝ (fun t => a θ t x) s
  temporalField : ∀ θ s, s ∈ slab b → ∀ x i, DifferentiableAt ℝ (fun t => Z θ t x i) s
  support : ∃ K : Set (State ι), IsCompact K ∧
    ∀ θ s, s ∈ slab b → ∀ x ∉ K, a θ s x = 0 ∧ Z θ s x = 0
  time : Joint b (fun θ => dt (a θ))
  value : ∀ i, Joint b (fun θ => component (Z θ) i)
  speed : ∀ i, Joint b (fun θ => dt (component (Z θ) i))
  second : ∀ i j, Joint b (fun θ s x => hess (a θ) s x i j)
  first : ∀ i j, Joint b (fun θ s x => jac (Z θ) s x i j)

theorem temporal_zero (hb : 0 < b) {s : ℝ} (hs : s ∈ slab b) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g s) (he : ∀ t ∈ slab b, g t = 0) : deriv g s = 0 := by
  have hu : UniqueDiffWithinAt ℝ (slab b) s := uniqueDiffOn_Icc (half_lt_self hb) s hs
  have hz : EqOn g (Function.const ℝ 0) (slab b) := fun _ ht => he _ ht
  rw [← hg.derivWithin hu, derivWithin_congr hz (he s hs), derivWithin_const]
  rfl

omit [Fintype ι] in
theorem spatial_zero {K : Set (State ι)} (hK : IsClosed K) {g : State ι → ℝ}
    (he : ∀ x ∉ K, g x = 0) (i : ι) (x : State ι) (hx : x ∉ K) : D i g x = 0 := by
  have ht : tsupport g ⊆ K := closure_minimal (Function.support_subset_iff'.mpr he) hK
  rw [D, fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport g from fun h => hx (ht h))]
  rfl

abbrev Derivatives (ι : Type) :=
  ℝ × State ι × State ι × (ι → State ι) × (ι → State ι)

def derivatives (b : ℝ) (a : Θ → Scalar ι) (Z : Θ → Vector ι) (p : Domain Θ ι b) :
    Derivatives ι :=
  let θ := p.1
  let s := p.2.1.val
  let x := p.2.2
  (dt (a θ) s x, Z θ s x, fun i => dt (component (Z θ) i) s x,
    hess (a θ) s x, jac (Z θ) s x)

variable {a : Θ → Scalar ι} {Z : Θ → Vector ι}

namespace CompactFamily

theorem continuous [TopologicalSpace Θ] (h : CompactFamily b a Z) :
    Continuous (derivatives b a Z) :=
  Continuous.prodMk h.time <| Continuous.prodMk (continuous_pi h.value) <|
    Continuous.prodMk (continuous_pi h.speed) <|
      Continuous.prodMk (continuous_pi fun i => continuous_pi (h.second i))
        (continuous_pi fun i => continuous_pi (h.first i))

theorem compact [PseudoMetricSpace Θ] [CompactSpace Θ] (h : CompactFamily b a Z)
    (hb : 0 < b) : HasCompactSupport (derivatives b a Z) := by
  obtain ⟨K,hK,hzero⟩ := h.support
  have : CompactSpace ↥(slab b) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine HasCompactSupport.intro
    ((isCompact_univ (X := Θ)).prod ((isCompact_univ (X := ↥(slab b))).prod hK)) ?_
  rintro ⟨θ,⟨s,hs⟩,x⟩ hx
  have hxK : x ∉ K := fun hx' => hx ⟨mem_univ _,mem_univ _,hx'⟩
  have ha : ∀ y ∉ K, a θ s y = 0 := fun y hy => (hzero θ s hs y hy).1
  have hz (i : ι) : ∀ y ∉ K, Z θ s y i = 0 := fun y hy => by
    rw [(hzero θ s hs y hy).2, Pi.zero_apply]
  refine Prod.ext (temporal_zero hb hs (h.temporal θ s hs x)
    (fun t ht => (hzero θ t ht x hxK).1)) ?_
  refine Prod.ext (hzero θ s hs x hxK).2 ?_
  refine Prod.ext (funext fun i => temporal_zero hb hs (h.temporalField θ s hs x i)
    (fun t ht => congrFun (hzero θ t ht x hxK).2 i)) ?_
  exact Prod.ext (funext fun i => funext fun j =>
    spatial_zero hK.isClosed (spatial_zero hK.isClosed ha i) j x hxK)
    (funext fun i => funext fun j => spatial_zero hK.isClosed (hz i) j x hxK)

end CompactFamily

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
