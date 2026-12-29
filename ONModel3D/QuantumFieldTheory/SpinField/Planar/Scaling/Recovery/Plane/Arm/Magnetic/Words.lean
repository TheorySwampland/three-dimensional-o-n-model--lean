module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! Products of side readings with one bounded function of the common
record form a commuting monoid of self-adjoint operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic

open Critical (Spacing)
open Filter
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Recover (pullback)
open Scaling.Equator.Contact.Outer
open Scaling.Equator.Contact.Outer.Multiply (Reduces)
open Hole (Reading)
open Intersection (H ops read_op read_commute applied closed bounded common swap)

variable (V : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) (S : Set (ℕ → Reading))

private theorem op_one : Law.op V (fun _ _ => 1) (fun _ _ => abs_one.le) = 1 := by
  refine Ultra.operator_one V (.of_forall fun p => ?_)
  change Law.row (fun _ _ => 1) p = 1
  simp only [Law.row, Complex.ofReal_one, Matrix.diagonal_one, map_one]

private theorem commute_closure {T : H V →L[ℂ] H V} (h : ∀ b ∈ S, Commute T (Multiply.Magnetic.op V b))
    {B : H V →L[ℂ] H V} (hB : B ∈ Submonoid.closure (ops V S)) : Commute T B := by
  induction hB using Submonoid.closure_induction with
  | mem B hB =>
    obtain ⟨b, hb, rfl⟩ := hB
    exact h b hb
  | one => exact Commute.one_right T
  | mul B C _ _ hB hC => exact hB.mul_right hC

def words : Submonoid (H V →L[ℂ] H V) where
  carrier := {g | ∃ (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1), Law.Outside V a (X ∪ Y) f ∧
    ∃ B ∈ Submonoid.closure (ops V S), Law.op V f hf * B = g}
  one_mem' := ⟨fun _ _ => 1, fun _ _ => abs_one.le, .of_forall fun _ _ _ _ => rfl, 1, one_mem _,
    by rw [op_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, ho, B, hB, rfl⟩ ⟨g, hg, ho', C, hC, rfl⟩
    refine ⟨_, Law.product_bound f g hf hg, ho.mul ho', B * C, mul_mem hB hC, ?_⟩
    have h : Commute (Law.op V g hg) B := commute_closure V S (fun b _ => Law.op_read V g hg b) hB
    rw [← Law.op_mul, mul_assoc, mul_assoc, ← mul_assoc B, ← h.eq, mul_assoc]

variable {V a X Y S}

theorem words_star {g : H V →L[ℂ] H V} (hg : g ∈ words V a X Y S) : star g = g := by
  obtain ⟨f, hf, _, B, hB, rfl⟩ := hg
  have hb : star B = B := by
    induction hB using Submonoid.closure_induction with
    | mem B hB =>
      obtain ⟨b, _, rfl⟩ := hB
      exact (Multiply.Magnetic.op_self V b).star_eq
    | one => exact star_one _
    | mul B C hB' hC' hB hC =>
      have h : Commute C B := commute_closure V S (fun b _ =>
        (commute_closure V S (fun c _ => read_commute V b c) hC').symm) hB'
      rw [star_mul, hB, hC, h.eq]
  have h : Commute (Law.op V f hf) B := commute_closure V S (fun b _ => Law.op_read V f hf b) hB
  rw [star_mul, hb, (Law.op_self V f hf).star_eq, h.eq]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (P : K →ₗᵢ[ℂ] H V) (D : VonNeumannAlgebra K)

/-- Side readings that reduce the physical space reduce the whole question
to the compressions of the common record. -/
theorem words_pull (hS : ∀ b ∈ S, Reduces P D (Multiply.Magnetic.op V b))
    (hZ : ∀ f hf, Law.Outside V a (X ∪ Y) f → pullback P (Law.op V f hf) ∈ D)
    {g : H V →L[ℂ] H V} (hg : g ∈ words V a X Y S) : pullback P g ∈ D := by
  obtain ⟨f, hf, ho, B, hB, rfl⟩ := hg
  have h : ∃ T ∈ D, ∀ x, B (P x) = P (T x) := by
    induction hB using Submonoid.closure_induction with
    | mem B hB =>
      obtain ⟨b, hb, rfl⟩ := hB
      exact ⟨_, (hS b hb).mem, (hS b hb).act⟩
    | one => exact ⟨1, one_mem D, fun _ => rfl⟩
    | mul B C _ _ hB hC =>
      obtain ⟨T, hT, h⟩ := hB
      obtain ⟨T', hT', h'⟩ := hC
      exact ⟨T * T', mul_mem hT hT', fun x => (congrArg B (h' x)).trans (h _)⟩
  obtain ⟨T, hT, h⟩ := h
  have he : pullback P (Law.op V f hf * B) = pullback P (Law.op V f hf) * T := by
    ext x
    exact congrArg (fun y => P.toContinuousLinearMap.adjoint (Law.op V f hf y)) (h x)
  rw [he]
  exact mul_mem (hZ f hf ho) hT

theorem words_total {hd : Disjoint X Y} {A B : Set (ℕ → Reading)} (hA : A ⊆ S) (hB : B ⊆ S) :
    bounded V a X Y hd A B ≤ (Submodule.span ℂ {y | ∃ g ∈ words V a X Y S,
      g (Ultra.vector V (Law.root a X Y hd)) = y}).topologicalClosure := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, _, ⟨f, hf, ho, rfl⟩, rfl⟩, rfl⟩
  refine ⟨_, ⟨f, hf, ho, _, mul_mem (Submonoid.subset_closure ⟨c, hB hc, rfl⟩)
    (Submonoid.subset_closure ⟨b, hA hb, rfl⟩), rfl⟩, ?_⟩
  change Law.op V f hf (Multiply.Magnetic.op V c (Multiply.Magnetic.op V b _)) = _
  have h₁ : Commute (Law.op V f hf) (Multiply.Magnetic.op V c) := Law.op_read V f hf c
  have h₂ : Commute (Law.op V f hf) (Multiply.Magnetic.op V b) := Law.op_read V f hf b
  rw [swap h₁, swap h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic
