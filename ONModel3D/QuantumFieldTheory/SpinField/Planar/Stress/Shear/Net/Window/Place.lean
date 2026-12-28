module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Removal

/-! Use a similarity to reduce the chosen physical ball to the
punctured unit ball. Every compactly supported window strictly within
the physical ball is recovered by placing its normalized version. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic)
open Insertion.Radial (state)
open Stress.Geometry

variable {a b : Block}

open Multiple.Expansion.Window (placeTest placeTest_image placeTest_support)
open Scaling.FirstZero (RegularLaw)

variable {x : Point 2} {r : Spacing}

def unitTest (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) : RealTest :=
  (r.val ^ (Δ - 3))⁻¹ • ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Scaling.Dilation.space r))
    (SchwartzMap.compSubConstCLM ℝ (-x) f))

theorem unit_apply (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) (y : Point 2) :
    unitTest Δ r x f y = (r.val ^ (Δ - 3))⁻¹ * f (r.val • y + x) := by
  change (r.val ^ (Δ - 3))⁻¹ * f (r.val • y - -x) = _
  rw [sub_neg_eq_add]

theorem unit_compact (Δ : ℝ) (r : Spacing) (x : Point 2) {f : RealTest}
    (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑(unitTest Δ r x f) :=
  ((hf.comp_homeomorph (Homeomorph.subRight (-x))).comp_homeomorph
    (Scaling.Dilation.space r).toHomeomorph).comp_left
      (g := fun z : ℝ => (r.val ^ (Δ-3))⁻¹ * z) (mul_zero _)

theorem unit_support (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) :
    tsupport ⇑(unitTest Δ r x f) ⊆ (fun y => r.val • y + x) ⁻¹' tsupport ⇑f := by
  have hc : Continuous (fun y : Point 2 => r.val • y + x) := by fun_prop
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage hc)
  intro y hy
  have hn := Function.mem_support.mp hy
  rw [unit_apply] at hn
  exact subset_tsupport f (right_ne_zero_of_mul hn)

theorem place_unit (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) :
    placeTest Δ r x (unitTest Δ r x f) = f := by
  apply SchwartzMap.ext
  intro y
  obtain ⟨u,hu⟩ := (Scaling.Dilation.space r).surjective (y-x)
  change r.val • u = y - x at hu
  rw [← eq_sub_iff_add_eq.mp hu, placeTest_image, unit_apply,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos r.property _).ne']

theorem unplace (Δ : ℝ) (r : Spacing) (x : Point 2) (a : Block) :
    (a.map (unitTest Δ r x)).place Δ r x = a := by
  have he : placeTest Δ r x ∘ (unitTest Δ r x ∘ a.f) = a.f :=
    funext fun i => place_unit _ _ _ _
  simp only [Block.place, Block.map, he]

theorem unit_interior (Δ : ℝ) (a : Block)
    (ha : ∀ i, HasCompactSupport ⇑(a.f i) ∧ x ∉ tsupport ⇑(a.f i) ∧
      ∀ y ∈ tsupport ⇑(a.f i), Critical.Interaction.radius (y-x) < r.val) :
    Interior (a.map (unitTest Δ r x)) := by
  constructor
  · intro i
    exact ⟨unit_compact Δ r x (ha i).1, fun h => (ha i).2.1
      (by simpa only [Set.mem_preimage, smul_zero, zero_add] using
        (unit_support Δ r x (a.f i) h))⟩
  · intro i y hy
    have he := (ha i).2.2 (r.val • y + x) (unit_support Δ r x _ hy)
    rw [add_sub_cancel_right, interaction_radius, radius_smul r.property.le] at he
    exact (mul_lt_iff_lt_one_right r.property).mp he

abbrev Atom := {a : Block // Interior a}

def placed (hm : HasProducts μ) (Δ : ℝ) (x : Point 2) (r : Spacing) (a : Atom) :=
  raw hm (a.val.place Δ r x)

def reflected (hm : HasProducts μ) (Δ : ℝ) (x : Point 2) (r : Spacing) (a : Atom) :=
  raw hm ((a.val.invert Δ).place Δ r x)

theorem placed_range (hm : HasProducts μ) (Δ : ℝ) (x : Point 2) (r : Spacing) :
    Set.range (placed hm Δ x r) = Law.punctured x r.val μ := by
  ext P
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a.val.n, a.val.l, placeTest Δ r x ∘ a.val.f, fun i => ?_, Law.product_ae hm _⟩
    have hf := a.property.1.compact i
    refine ⟨Multiple.Expansion.Window.placeTest_compact Δ r x hf, ?_, ?_⟩
    · intro hx
      obtain ⟨y,hy,he⟩ := placeTest_support Δ r x hf hx
      have hz : r.val • y = 0 := add_right_cancel (he.trans (zero_add x).symm)
      exact (a.property.1 i).nonzero hy ((smul_eq_zero.mp hz).resolve_left r.property.ne')
    · intro y hy
      obtain ⟨u,hu,rfl⟩ := placeTest_support Δ r x hf hy
      rw [add_sub_cancel_right, interaction_radius, radius_smul r.property.le]
      exact (mul_lt_iff_lt_one_right r.property).mpr (a.property.2 i u hu)
  · rintro ⟨n,l,f,hf,hP⟩
    let a : Block := ⟨n,l,f⟩
    refine ⟨⟨a.map (unitTest Δ r x), unit_interior Δ a hf⟩, ?_⟩
    change raw hm ((a.map (unitTest Δ r x)).place Δ r x) = P
    rw [unplace]
    apply Lp.ext
    filter_upwards [Law.product_ae hm a.tests, hP] with ω h₁ h₂
    exact h₁.trans h₂.symm

theorem placed_total (hm : RegularLaw μ) (h : RepresentsCompactMoments μ K)
    (Δ : ℝ) (x : Point 2) (r : Spacing) :
    localSpace μ x r.val =
      (Submodule.span ℝ (Set.range (placed hm.products Δ x r))).topologicalClosure := by
  rw [placed_range]
  exact Law.localSpace_eq_punctured hm h x r.val

theorem place_inner (hm : HasProducts μ) (hc : ConformalLaw μ Δ)
    (ha : a.compact) (hb : b.compact) (r : Spacing) (x : Point 2) :
    ⟪raw hm (a.place Δ r x), raw hm (b.place Δ r x)⟫ = ⟪raw hm a,raw hm b⟫ := by
  rw [inner_raw, inner_raw]
  refine Eq.trans ?_ (Block.place_law hc (Block.compact_join ha hb) r x).mixedMoment_eq.symm
  exact congrArg (fun d : Block => mixedMoment μ d.tests)
    (Block.map_join (placeTest Δ r x) a b).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end
