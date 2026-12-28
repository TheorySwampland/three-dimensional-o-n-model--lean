module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Regular

/-! Compactness of the geometry needed in the two-window experiment.
The same set works at every sufficiently small radius, independently
of the windows and the position of the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic Points Proper)
open Insertion.Radial (state inv_ne inv_radius inv_injective)
open Stress.Geometry

variable {x : Point 2} {r : Spacing} {f g : RealTest}

variable (S : Support)

def windowSet : Set (Point 2 × Points) := S.region ×ˢ (S.left ×ˢ S.right)

def chart (p : Point 2 × Points) : Points :=
  (inversion (p.2.1 - p.1), inversion (p.2.2 - p.1))

def domain : Set Points := chart '' windowSet S

def orbit : Set Points := ⋃ i : Fin 4, (orient i false) '' domain S

theorem chart_ne {p : Point 2 × Points} (hp : p ∈ windowSet S) :
    p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ p.2.1 ≠ p.2.2 :=
  ⟨fun he => Set.disjoint_left.mp S.apart_left hp.1 (he ▸ hp.2.1),
   fun he => Set.disjoint_left.mp S.apart_right hp.1 (he ▸ hp.2.2),
   fun he => Set.disjoint_left.mp S.apart hp.2.1 (he.symm ▸ hp.2.2)⟩

theorem domain_compact : IsCompact (domain S) := by
  refine (S.compact.prod (S.compact_left.prod S.compact_right)).image_of_continuousOn ?_
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := chart_ne S hp
  have ht : ContinuousAt (fun z : Point 2 × Points => inversion (z.2.1 - z.1)) p :=
    (Insertion.Radial.inv_continuousAt (sub_ne_zero.mpr h₁)).comp
      (f := fun z : Point 2 × Points => z.2.1 - z.1) (by fun_prop)
  have hu : ContinuousAt (fun z : Point 2 × Points => inversion (z.2.2 - z.1)) p :=
    (Insertion.Radial.inv_continuousAt (sub_ne_zero.mpr h₂)).comp
      (f := fun z : Point 2 × Points => z.2.2 - z.1) (by fun_prop)
  exact (show ContinuousAt chart p from ht.prodMk_nhds hu).continuousWithinAt

theorem domain_regular : Positive.Regular (domain S) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := chart_ne S hp
  exact ⟨inv_ne (sub_ne_zero.mpr h₁), inv_ne (sub_ne_zero.mpr h₂),
    inv_injective.ne (fun he => h₃ (sub_left_inj.mp he))⟩

theorem orbit_compact : IsCompact (orbit S) :=
  isCompact_iUnion fun i => (domain_compact S).image (orient_continuous i false)

theorem orbit_regular : Positive.Regular (orbit S) := by
  intro v hv
  obtain ⟨i,p,hp,rfl⟩ := Set.mem_iUnion.mp hv
  exact (domain_regular S p hp).turns i

theorem weight_bound (Δ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ v ∈ domain S, weight Δ v ≤ A := by
  have hc : ContinuousOn (weight Δ) (domain S) :=
    fun v hv => (weight_continuous Δ (domain_regular S v hv)).continuousWithinAt
  obtain ⟨A,hA⟩ := (domain_compact S).exists_bound_of_continuousOn hc
  exact ⟨|A| + 1, by positivity, fun v hv => (le_abs_self _).trans
    ((hA v hv).trans ((le_abs_self A).trans (le_add_of_nonneg_right one_pos.le)))⟩

theorem on_domain (hx : x ∈ S.region) (hf : tsupport ⇑f ⊆ S.left)
    (hg : tsupport ⇑g ⊆ S.right) {y : Config 2 2} (hy : Supported f g y) :
    relative x y ∈ domain S :=
  ⟨(x,y 0,y 1), ⟨hx,hf hy.1,hg hy.2⟩, rfl⟩

theorem on_orbit {v : Points} (hv : v ∈ domain S) (i : Fin 4) :
    orient i false v ∈ orbit S := Set.mem_iUnion.mpr ⟨i,v,hv,rfl⟩

theorem apart_small :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S.region, ∀ y ∈ S.left ∪ S.right, t < radius (y-x) := by
  have hC := S.compact.prod (S.compact_left.union S.compact_right)
  have hd : Disjoint S.region (S.left ∪ S.right) := Set.disjoint_union_right.mpr
    ⟨S.apart_left,S.apart_right⟩
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ S.region ×ˢ (S.left ∪ S.right), t < radius (p.2-p.1) := by
    refine hC.eventually_forall_of_forall_eventually ?_
    intro p hp
    have hn : p.2 ≠ p.1 := fun e => Set.disjoint_left.mp hd hp.1 (e ▸ hp.2)
    have hc : Continuous (fun z : ℝ × Point 2 × Point 2 => radius (z.2.2-z.2.1)) :=
      continuous_radius.comp (by fun_prop)
    exact (isOpen_lt continuous_fst hc).mem_nhds (radius_pos (sub_ne_zero.mpr hn))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with t ht x hx y hy
  exact ht (x,y) ⟨hx,hy⟩

theorem far
    (ht : ∀ y ∈ S.left ∪ S.right, r.val < radius (y-x))
    (hf : tsupport ⇑f ⊆ S.left) (hg : tsupport ⇑g ⊆ S.right) : Far x r f g :=
  ⟨S.compact_left.of_isClosed_subset (isClosed_tsupport _) hf,
   S.compact_right.of_isClosed_subset (isClosed_tsupport _) hg,
   S.apart.mono hf hg, fun y hy => ht y (.inl (hf hy)), fun y hy => ht y (.inr (hg hy))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
