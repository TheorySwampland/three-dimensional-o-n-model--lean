module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra.Small

/-! Finite coefficient operations respect rapid agreement of readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {f g h f' g' : ℕ → regular hk} {I : Type*}

theorem Close.refl (f : ℕ → regular hk) : Close f f := by
  rw [Close,sub_self]
  exact Small.zero hk

theorem Close.symm (hf : Close f g) : Close g f := by
  unfold Close at *
  rw [← neg_sub]
  exact hf.neg

theorem Close.trans (hf : Close f g) (hg : Close g h) : Close f h := by
  unfold Close at *
  rw [← sub_add_sub_cancel f g h]
  exact hf.add hg

theorem Close.moderate (hf : Close f g) (hg : Moderate g) : Moderate f := by
  have ht := (show Small (f-g) from hf).moderate.add hg
  rwa [sub_add_cancel] at ht

theorem Close.add (hf : Close f f') (hg : Close g g') : Close (f+g) (f'+g') := by
  unfold Close at *
  rw [add_sub_add_comm]
  exact hf.add hg

theorem Close.sub (hf : Close f f') (hg : Close g g') : Close (f-g) (f'-g') := by
  unfold Close at *
  rw [sub_sub_sub_comm]
  exact hf.sub hg

theorem Close.smul (hf : Close f g) (c : ℝ) : Close (c • f) (c • g) := by
  unfold Close at *
  have hs := hf.smul c
  rw [smul_sub] at hs
  exact hs

theorem Close.sum (s : Finset I) (u : I → ℕ → regular hk) (v : I → ℕ → regular hk)
    (hu : ∀ i ∈ s, Close (u i) (v i)) :
    Close (fun n => ∑ i ∈ s, u i n) (fun n => ∑ i ∈ s, v i n) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using! Close.refl (0 : ℕ → regular hk)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hu i (mem_insert_self ..)).add (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem Close.product (hf : Close f f') (hg : Close g g')
    (hh : Moderate f) (hi : Moderate g) : Close (productSeq f g) (productSeq f' g') := by
  have he : productSeq f g - productSeq f' g' =
      productSeq (f-f') g + productSeq (g-g') f' := by
    funext n
    simp only [productSeq,Pi.add_apply,Pi.sub_apply]
    rw [times_comm (f n - f' n), show times (g n) (f n - f' n) = _ from
      map_sub (multiply (g n)) (f n) (f' n), times_comm (g n - g' n),
      show times (f' n) (g n - g' n) = _ from map_sub (multiply (f' n)) (g n) (g' n)]
    change times (f n) (g n) - times (f' n) (g' n) =
      times (g n) (f n) - times (g n) (f' n) + (times (f' n) (g n) - times (f' n) (g' n))
    rw [times_comm (g n) (f n),times_comm (g n) (f' n),sub_add_sub_cancel]
  rw [Close,he]
  exact ((show Small (f-f') from hf).product hi).add
    ((show Small (g-g') from hg).product (hf.symm.moderate hh))

theorem Close.observe (hf : Close f g) (e : Estimates hk) (S : ℕ → Finset Site) :
    Close (observe e S f) (observe e S g) := by
  have he : Insertion.observe e S f - Insertion.observe e S g = Insertion.observe e S (f-g) := by
    funext n
    exact (map_sub (finite_step e (S n)) _ _).symm
  rw [Close,he]
  exact (show Small (f-g) from hf).observe e S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
