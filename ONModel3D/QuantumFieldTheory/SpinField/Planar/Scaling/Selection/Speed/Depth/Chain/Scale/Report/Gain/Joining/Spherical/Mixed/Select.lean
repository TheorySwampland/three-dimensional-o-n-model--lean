module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Scalar
import Mathlib.Tactic.Linarith

/-! For a single additive reading of a scalar it suffices to
select one large summand. Keeping the linear continuation arbitrary
allows the selection to pass through products and ancestor packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {x : Space J} {P : Space J → Prop} {c : ℝ}

def Selects (χ : J →+ E) (x : Space J) (P : Space J → Prop) (c : ℝ) : Prop :=
  ∀ O : Space J →ₗ[J] J, ∃ y, P y ∧ ‖χ (O x)‖ ≤ c * ‖χ (O y)‖

theorem Selects.fixed (hx : P x) (hc : 1 ≤ c) : Selects χ x P c :=
  fun _ => ⟨_,hx,le_mul_of_one_le_left (norm_nonneg _) hc⟩

theorem Selects.along (h : Selects χ x P c) (W : Module.End J (Space J))
    {Q : Space J → Prop} (hq : ∀ y, P y → Q (W y)) : Selects χ (W x) Q c := by
  intro O
  obtain ⟨y,hy,he⟩ := h (O.comp W)
  exact ⟨_,hq y hy,he⟩

def attach (x : Space J) : Module.End J (Space J) where
  toFun y := y*x
  map_add' y z := add_mul y z x
  map_smul' _ _ := smul_mul_assoc _ _ _

variable {ι : Type} {s : Finset ι} {a : ι → Space J} {b : ι → ℝ} {R : ι → Space J → Prop}

theorem Selects.product (hc : ∀ i, 0 ≤ b i) (hs : ∀ i ∈ s, Selects χ (a i) (R i) (b i)) :
    Selects χ (∏ i ∈ s, a i)
      (fun y => ∃ f : ι → Space J, (∀ i ∈ s, R i (f i)) ∧ y = ∏ i ∈ s, f i)
      (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact fixed ⟨a,by simp,by simp⟩ le_rfl
  | @insert i s hi ih =>
    intro O
    obtain ⟨u,hu,hx⟩ := hs i (mem_insert_self _ _) (O.comp (attach (∏ j ∈ s, a j)))
    obtain ⟨y,⟨f,hf,rfl⟩,hy⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
      (O.comp (attach u))
    refine ⟨_,⟨Function.update f i u,?_,rfl⟩,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using hu
      simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hf j hj
    have he : (∏ j ∈ s, Function.update f i u j) = ∏ j ∈ s, f j :=
      prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    rw [prod_insert hi,prod_insert hi,prod_insert hi,Function.update_self,he,mul_assoc]
    change ‖χ (O ((∏ j ∈ s, a j)*u))‖ ≤ (∏ j ∈ s, b j) * ‖χ (O ((∏ j ∈ s, f j)*u))‖ at hy
    rw [mul_comm _ u,mul_comm _ u] at hy
    exact hx.trans (mul_le_mul_of_nonneg_left hy (hc i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
