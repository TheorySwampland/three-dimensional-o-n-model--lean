module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Price
import Mathlib.Tactic.Positivity

/-! Combine the finitely many coefficient samples with uniform field and row orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

theorem Price.add (h : Price l y hh S n V G) (g : Price l y hh S n W H)
    (hy : PositiveScale l y) :
    Price l y hh S n (fun i => V i + W i) (fun i => G i + H i) := by
  constructor
  · obtain ⟨j,hj,a,C,hC,hg⟩ := h.1
    obtain ⟨j',_,a',D,hD,hh'⟩ := g.1
    refine ⟨max j j',hj.trans (le_max_left ..),max a a',C+D,by positivity,?_⟩
    filter_upwards [hg,hh',hy.pos] with i hg hh' hi
    rw [add_mul]
    exact (hg.mono (by positivity) (le_max_left ..) (le_max_left ..) le_rfl).add
      (hh'.mono (by positivity) (le_max_right ..) (le_max_right ..) le_rfl)
  intro k hk
  obtain ⟨e,he,b,hb,u,C,hC,hv⟩ := h.2 k hk
  obtain ⟨e',he',b',hb',v,D,hD,hw⟩ := g.2 k hk
  refine ⟨min e e',lt_min he he',min b b',lt_min hb hb',max u v+1,C+D,by positivity,?_⟩
  filter_upwards [hv,hw,Inset.prices hy u v] with i hv hw hi
  rw [add_mul]
  exact (add_rep (by omega) (lt_min he he') (lt_min hb hb')
    (hv.mono le_rfl (min_le_left ..) le_rfl (min_le_left ..) le_rfl)
    (hw.mono le_rfl (min_le_right ..) le_rfl (min_le_right ..) le_rfl)).mono
      le_rfl le_rfl le_rfl le_rfl hi

theorem Price.sum {J : Type} {T : Finset J}
    {X : J → ∀ i, Hilbert (q i)} {F : J → ∀ i, Reverse.Row A (S i)}
    (hy : PositiveScale l y) (h : ∀ j ∈ T, Price l y hh S n (X j) (F j)) :
    Price l y hh S n (fun i => ∑ j ∈ T, X j i) (fun i => ∑ j ∈ T, F j i) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using Price.zero hy hh S n
  | @insert j T hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun a ha => h a (mem_insert_of_mem ha)) hy

theorem Price.congr (h : Price l y hh S n V G) (hv : ∀ᶠ i in l, V i = W i)
    (hg : ∀ᶠ i in l, G i = H i) : Price l y hh S n W H := by
  constructor
  · obtain ⟨j,hj,a,C,hC,h₁⟩ := h.1
    refine ⟨j,hj,a,C,hC,?_⟩
    filter_upwards [hg,h₁] with i hi h₁
    rwa [← hi]
  intro k hk
  obtain ⟨e,he,b,hb,u,C,hC,h₁⟩ := h.2 k hk
  refine ⟨e,he,b,hb,u,C,hC,?_⟩
  filter_upwards [hv,h₁] with i hi h₁
  rwa [← hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
