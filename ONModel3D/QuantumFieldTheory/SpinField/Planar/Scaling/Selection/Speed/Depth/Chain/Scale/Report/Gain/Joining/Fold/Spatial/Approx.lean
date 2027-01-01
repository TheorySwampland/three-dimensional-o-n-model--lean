module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Price

/-! Control a smaller-box representative in one moment and its error in another.
The representative is kept through the next ordinary prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

def Approx (p : Letters A) (hn : n ≤ N) (R r : ℕ) (D E : ℝ) (f : Test A N) : Prop :=
  ∃ g : Test A n, normAt p R g ≤ D ∧ normAt p r (f - lift hn g) ≤ E

namespace Approx

variable {hn : n ≤ N}

theorem mono (h : Approx p hn R r D E f) (hR : k ≤ R) (hr : j ≤ r)
    {D' E' : ℝ} (hD : D ≤ D') (hE : E ≤ E') : Approx p hn k j D' E' f := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨u,(normAt_mono p hR _).trans (hu.trans hD),(normAt_mono p hr _).trans (hv.trans hE)⟩

theorem enlarge (h : Approx p hn R r D E f) (hm : m ≤ N) (h' : n ≤ m) :
    Approx p hm R r D E f := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨lift h' u,by rwa [normAt_lift],hv⟩

theorem start (hn : n ≤ N) (u : Test A n) (h : normAt p R (lift hn u) ≤ D) (hE : 0 ≤ E) :
    Approx p hn R r D E (lift hn u) := by
  rw [normAt_lift] at h
  refine ⟨u,h,?_⟩
  rw [sub_self]
  exact Reverse.normAt_bound p _ hE (fun _ => by simpa using hE)

theorem add (h : Approx p hn R r D E f) (h' : Approx p hn R r B C g)
    (hR : 0 < R) (hr : 0 < r) : Approx p hn R r (D+B) (E+C) (f+g) := by
  obtain ⟨u,hu,hv⟩ := h
  obtain ⟨v,hw,hz⟩ := h'
  refine ⟨u+v,(Paid.norm_add p hR _ _).trans (add_le_add hu hw),?_⟩
  rw [map_add,add_sub_add_comm]
  exact (Paid.norm_add p hr _ _).trans (add_le_add hv hz)

theorem sum {I : Type} {s : Finset I} {F : I → Test A N}
    (h : ∀ i ∈ s, Approx p hn R r D E (F i)) (hR : 0 < R) (hr : 0 < r) :
    Approx p hn R r (s.card * D) (s.card * E) (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]
    refine ⟨0,Reverse.normAt_bound _ _ le_rfl (fun _ => by simp),?_⟩
    rw [map_zero,sub_zero]
    exact Reverse.normAt_bound _ _ le_rfl (fun _ => by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_mul,one_mul,add_comm (_ * D),add_comm (_ * E)]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj)) hR hr

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
