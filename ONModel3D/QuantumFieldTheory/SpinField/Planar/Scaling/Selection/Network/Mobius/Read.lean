module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of the readings of marked diagrams in the drawing and in the
law, up to the closure of the valid drawings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Filter MvPolynomial
open Critical.Interaction (Kernel)
open Diagram (Shape Data Drawing Graph Branch first last center size Valid)
open Diagram.Weight (validClosure legalWindow)
open scoped Topology

namespace Table

variable {I : Type*} {l : Filter I} {K : I → Kernel 2} {K₀ : Kernel 2} {Δ : I → ℝ} {Δ₀ : ℝ}
    {κ : Type} [Fintype κ] {k : I → Kit κ} {k₀ : Kit κ} {A B : ℝ} {s : Shape}
    {x : I → Data s} {x₀ : Data s}

theorem Converges.prod {J : Type} (D : Finset J) {T : J → I → Table} {T₀ : J → Table}
    {V : J → Set (Point 2)} (h : ∀ j ∈ D, Converges l (T j) (T₀ j) (V j))
    (hd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (V i) (V j)) :
    Converges l (fun a => ∏ j ∈ D, T j a) (∏ j ∈ D, T₀ j) (⋃ j ∈ D, V j) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Converges.const (l := l) (clean_one (U := _))
  | insert j D hj ih =>
    simp only [Finset.prod_insert hj,Finset.set_biUnion_insert]
    refine (h j (Finset.mem_insert_self _ _)).mul
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) fun i hi k hk =>
        hd i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)) ?_
    refine Set.disjoint_iUnion₂_right.mpr fun i hi => ?_
    exact hd j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
      fun he => hj (he ▸ hi)

/-- The table of a leg. -/
theorem Converges.leg {y : I → Point 2} {y₀ : Point 2} {r : I → ℝ} {r₀ : ℝ} (α : Fin 2)
    (hy : Tendsto y l (𝓝 y₀)) (hr : Tendsto r l (𝓝 r₀)) (hΔ : Tendsto Δ l (𝓝 Δ₀)) (h₀ : 0 < r₀) :
    Converges l (fun a => (r a)^Δ a • (X (α,y a) : Table)) (r₀^Δ₀ • X (α,y₀)) (Ball y₀ r₀) := by
  have hm (z : Point 2) : (X (α,z) : Table) = monic (fun _ : Fin 1 => α) fun _ => z := by
    rw [monic,Fin.prod_univ_one]
  refine Converges.smul ?_ (hr.rpow hΔ (Or.inl h₀.ne'))
  simp only [hm]
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ _ => α,fun _ _ => 1,fun _ => 1,fun a _ _ => y a,
    fun _ _ => y₀,fun a => ?_,?_,fun _ => tendsto_const_nhds,
    fun _ => tendsto_pi_nhds.mpr fun _ => hy,fun _ => Function.injective_of_subsingleton _,
    fun _ _ => ?_⟩
  · rw [Fintype.sum_unique,one_smul]
  · rw [Fintype.sum_unique,one_smul]
  · change radius (y₀ - y₀) < r₀
    rwa [sub_self,radius_zero]

/-- The table of every branch follows the drawing and the law. -/
theorem tree_converges (hA : 4096 ≤ A) (hB : A^2 < B) (hx₀ : x₀ ∈ validClosure A B s)
    (hx : Tendsto x l (𝓝 x₀)) (hkids : ∀ a p, kids B (x a) p = kids B x₀ p)
    (hlabel : ∀ a i, ((x a).1 i).2.2 = (x₀.1 i).2.2) (hΔ : Tendsto Δ l (𝓝 Δ₀))
    (hk : Kit.Converges l k k₀) (hK : Kernels l K K₀) (hs : ∀ a, Symmetric (K a))
    (hs₀ : Symmetric K₀) (n : ℕ) (i : Branch s) :
    Converges l (fun a => tree (K a) (Δ a) (k a) B (x a) n i) (tree K₀ Δ₀ k₀ B x₀ n i)
      (Ball (center x₀ (first i)) (extent B x₀ i)) := by
  have hB₁ : 1 ≤ B := by nlinarith only [hA,hB]
  induction n generalizing i with
  | zero => exact Converges.const clean_one
  | succ n ih =>
    cases i with
    | inl i =>
      have hc := (continuous_center (s := s) (.inl i)).continuousAt.tendsto.comp hx
      have hr := (continuous_size (s := s) B (.inl i)).continuousAt.tendsto.comp hx
      have h := Converges.leg (x₀.1 i).2.2 hc hr hΔ (x₀.1 i).2.1.property
      have he : (fun a => tree (K a) (Δ a) (k a) B (x a) (n+1) (.inl i)) = fun a =>
          size B (x a) (.inl i)^Δ a • (X ((x₀.1 i).2.2,center (x a) (.inl i)) : Table) := by
        funext a
        rw [← hlabel a i]
        rfl
      rw [he]
      exact h
    | inr i =>
      have hc := (continuous_center (s := s) (first (.inr i))).continuousAt.tendsto.comp hx
      have hr : Tendsto (fun a => ((x a).2 i).2.val) l (𝓝 (x₀.2 i).2.val) :=
        (show Continuous fun x : Data s => (x.2 i).2.val by fun_prop).continuousAt.tendsto.comp hx
      let J := kids B x₀ (some (.inr i))
      have hP := (Converges.prod J (fun j _ => ih j) fun a ha b hb hab =>
        kids_apart hA hB hx₀ ha hb hab).mono
          (V := Ball (x₀.2 i).1 ((x₀.2 i).2.val * unit))
          (Set.iUnion₂_subset fun j hj => kids_inside hA hB hx₀ hj)
      have h := hP.run hB₁ hΔ hc hr (x₀.2 i).2.property hk hK hs hs₀ (s.2.2 i)
      have he : (fun a => tree (K a) (Δ a) (k a) B (x a) (n+1) (.inr i)) = fun a =>
          run (K a) (Δ a) (k a) B ((x a).2 i).1 ((x a).2 i).2.val (s.2.2 i + 1)
            (∏ j ∈ J, tree (K a) (Δ a) (k a) B (x a) n j) := by
        funext a
        change run _ _ _ _ _ _ _ (∏ j ∈ kids B (x a) (some (.inr i)), _) = _
        rw [hkids a]
      rw [he]
      exact h

/-- The reading of a diagram depends continuously on the drawing and on
the law, up to the closure of the valid drawings. -/
theorem diagram_tendsto (hA : 4096 ≤ A) (hB : A^2 < B) (hx₀ : x₀ ∈ validClosure A B s)
    (hx : Tendsto x l (𝓝 x₀)) (hΔ : Tendsto Δ l (𝓝 Δ₀)) (hk : Kit.Converges l k k₀)
    (hK : Kernels l K K₀) (hs : ∀ a, Symmetric (K a)) (hs₀ : Symmetric K₀) :
    Tendsto (fun a => diagram (K a) (Δ a) (k a) B (x a)) l (𝓝 (diagram K₀ Δ₀ k₀ B x₀)) := by
  let D : Set I := {a | (∀ p, kids B (x a) p = kids B x₀ p) ∧
    ∀ i, ((x a).1 i).2.2 = (x₀.1 i).2.2}
  have hlabel : ∀ᶠ y in 𝓝 x₀, ∀ i, (y.1 i).2.2 = (x₀.1 i).2.2 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun y : Data s => (y.1 i).2.2 := by fun_prop
    exact hc.continuousAt.eventually (IsOpen.mem_nhds (isOpen_discrete {(x₀.1 i).2.2}) rfl)
  have hD : D ∈ l := hx.eventually
    ((kids_stable (by linarith only [hA]) hB hx₀).and hlabel)
  let l' : Filter D := comap Subtype.val l
  have hv : Tendsto (Subtype.val : D → I) l' l := tendsto_comap
  have hr : Set.range (Subtype.val : D → I) ∈ l := by rwa [Subtype.range_val]
  refine (tendsto_comap'_iff hr).mp ?_
  have hk' : Kit.Converges l' (fun a : D => k a.val) k₀ :=
    ⟨fun i j => (hk.entry i j).comp hv,fun a => hk.inner a.val,fun a => hk.outer a.val,
      hk.inside,hk.outside⟩
  have hK' : Kernels l' (fun a : D => K a.val) K₀ := by
    intro n i y y₀ hy₀ hy
    have hm : map Subtype.val l' = l := map_comap_of_mem hr
    classical
    let z (a : I) : Config 2 n := if h : a ∈ D then y ⟨a,h⟩ else y₀
    have hz (a : D) : z a.val = y a := dite_eq_left a.property
    have hzt : Tendsto z l (𝓝 y₀) := by
      rw [← hm]
      exact tendsto_map'_iff.mpr (hy.congr fun a => (hz a).symm)
    exact ((hK n i z y₀ hy₀ hzt).comp hv).congr fun a => by
      change K a.val n i (z a.val) = _
      rw [hz]
  have h := Converges.prod (kids B x₀ none) (fun j _ => tree_converges hA hB hx₀ (hx.comp hv)
    (fun a : D => a.property.1) (fun a : D => a.property.2) (hΔ.comp hv) hk' hK'
    (fun a => hs a.val) hs₀ (Fintype.card (Branch s)) j) fun i hi j hj hij =>
      kids_apart hA hB hx₀ hi hj hij
  refine (h.value hK' (fun a => hs a.val) hs₀).congr fun a => ?_
  change _ = value _ (∏ j ∈ kids B (x a.val) none, _)
  rw [a.property.1]
  rfl

/-- The normalized reading of one law is a Borel function of the graph. -/
theorem measurable_diagram {K : Kernel 2} {Δ : ℝ} {k : Kit κ} (hA : 4096 ≤ A) (hB : A^2 < B)
    (hB₀ : 0 < B) (hK : ∀ n i x, Function.Injective x → ContinuousAt (K n i) x)
    (hs : Symmetric K) (hi : ∀ i, k.inner i ∈ Clean (Ball 0 unit))
    (ho : ∀ i, k.outer i ∈ Clean (Inner 0 1)) :
    Measurable (fun ω : Graph A B => diagram K Δ k B (Diagram.Normalize.repr hB₀ ω)) := by
  refine Diagram.measurable_graph fun s => ?_
  have hc : Continuous (fun x : Drawing A B s => diagram K Δ k B x.val) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact diagram_tendsto (K := fun _ => K) (Δ := fun _ => Δ) (k := fun _ => k) hA hB
      (subset_closure x.property) continuous_subtypeVal.continuousAt tendsto_const_nhds
      ⟨fun _ _ => tendsto_const_nhds,fun _ => rfl,fun _ => rfl,hi,ho⟩
      (fun n i y y₀ hy ht => (hK n i y₀ hy).tendsto.comp ht) (fun _ => hs) hs
  exact hc.measurable.comp (Diagram.Normalize.measurable_drawing hB₀)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
