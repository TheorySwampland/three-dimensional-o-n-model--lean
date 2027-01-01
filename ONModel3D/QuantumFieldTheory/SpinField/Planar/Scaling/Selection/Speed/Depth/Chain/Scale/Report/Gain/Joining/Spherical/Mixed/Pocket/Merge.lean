module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Batch
import Mathlib.Tactic.Positivity

/-! A split can continue recursively in another chart. Each of the
alternatives uses exactly the same multiplicity for the descendants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {x y : Space J} {P Q : Space J → Prop} {a c : ℝ}

theorem select_chain (h : Selects χ x P c) (hc : 0 ≤ c)
    (hh : ∀ y, P y → Selects χ y Q a) :
    Selects χ x Q (c*a) := by
  intro O
  obtain ⟨u,hu,he⟩ := h O
  obtain ⟨v,hv,hv'⟩ := hh u hu O
  exact ⟨v,hv,he.trans ((mul_le_mul_of_nonneg_left hv' hc).trans_eq (mul_assoc ..).symm)⟩

theorem through (h : Selects χ x P c) (hc : 0 ≤ c) (W : Module.End J (Space J))
    (hh : ∀ y, P y → Selects χ (W y) Q 1) :
    Selects χ (W x) Q c := by
  have he := h.along W (Q := fun y => Selects χ y Q 1) hh
  simpa only [mul_one] using select_chain he hc (Q := Q) (a := 1) (fun _ hi => hi)

theorem pair {n : ℕ} {u v : ℕ → Space J} (h : Selects χ y P c)
    (he : ∀ O : Space J →ₗ[J] J,
      O x = O y + ∑ i ∈ range n, (O (u i) - O (v i)))
    (hu : ∀ i < n, Selects χ (u i) P c) (hv : ∀ i < n, Selects χ (v i) P c) :
    Selects χ x P ((1+2*n)*c) := by
  have hs := Selects.fixed (P := fun y => Selects χ y P c) (χ := χ) h le_rfl
  have hh := hs.paired le_rfl he hu hv
  rw [mul_one] at hh
  exact select_chain hh (by positivity) (fun _ hi => hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Multiply all children with one shared allowance for their
pairwise disjoint previous charges. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {Y : ι → Space J} {p c : ι → ℝ}

local notation "One" => Record b L D F χ C a g z d s K η
local notation "All₀" => Bundle b L D F χ C a g z d s K η f

set_option maxHeartbeats 850000 in
theorem merge (h : Fit F) (hr : Rate χ C a) (hd : 4 ≤ d)
    (ht : ∀ i ∈ I, One (f i) (p i) (Y i))
    (hh : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → g.Separate d F.ratio.val (f i) (f j))
    (he : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Apart (band F) F.ratio.val ((g.place z).2 (f i)) ((g.place z).2 (f j))) :
    All₀ I (∏ i ∈ I, p i) (∏ i ∈ I, Y i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    refine ⟨⊥,⟨valid_bot,fun _ => Set.empty_subset _,fun _ _ h => False.elim h⟩,?_⟩
    rw [paid_bot,mul_zero,Real.exp_zero,one_mul]
    exact Ticket.nil b L D h hr _
  | @insert i I hi ih =>
    have hu : I ⊆ insert i I := subset_insert ..
    have hk := mem_insert_self i I
    have hx j (hj : j ∈ I) := (ne_of_mem_of_not_mem hj hi).symm
    obtain ⟨A,ha,h₁⟩ := ht i hk
    obtain ⟨T,ht',h₂⟩ := ih (fun j hj => ht j (hu hj))
      (fun _ hj _ hl => hh _ (hu hj) _ (hu hl)) (fun _ hj _ hl => he _ (hu hj) _ (hu hl))
    have hu' j (hj : j ∈ I) := hh _ hk _ (hu hj) (hx j hj)
    obtain ⟨hv,hs⟩ := ht'.extend ha hd F.ratio_ge hu'
    refine ⟨A ⊔ T,hv,?_⟩
    rw [prod_insert hi,prod_insert hi,ha.valid.paid_sup ht'.valid hs,mul_add,Real.exp_add,
      mul_mul_mul_comm]
    refine h₁.mul h₂ h hr ?_ ?_ ?_
    · rintro x y hx' ⟨j,hj,hy⟩
      exact hx'.1.1.apart hy.1.1 (he _ hk _ (hu hj) (hx j hj))
    · exact fun x hx' => ⟨i,hk,ht'.keep hd hu' hx'⟩
    rintro y ⟨j,hj,hy⟩
    exact ⟨j,hu hj,ha.keep hd (hu' j hj) hy⟩

theorem product (h : Fit F) (hr : Rate χ C a) (hd : 4 ≤ d)
    (hc : ∀ i, 0 ≤ c i)
    (ht : ∀ i ∈ I, Selects χ (Y i) (One (f i) (p i)) (c i))
    (hh : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → g.Separate d F.ratio.val (f i) (f j))
    (he : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Apart (band F) F.ratio.val ((g.place z).2 (f i)) ((g.place z).2 (f j))) :
    Selects χ (∏ i ∈ I, Y i) (All₀ I (∏ i ∈ I, p i)) (∏ i ∈ I, c i) := by
  intro O
  obtain ⟨_,⟨v,hv,rfl⟩,ho⟩ := Selects.product hc ht O
  exact ⟨_,merge h hr hd hv hh he,ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
