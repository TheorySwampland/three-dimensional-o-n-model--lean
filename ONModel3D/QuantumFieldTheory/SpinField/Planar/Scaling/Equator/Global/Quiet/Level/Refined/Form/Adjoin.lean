module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Factor
public import UniqueCFT.Entropy.Planar.Diagonal.Approx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Adjoining a fixed algebra to moving matrix approximants still
recovers both vector evaluations of a relative entropy test.
The mutual information contribution only requires a finite test
on the fixed side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form

open Filter MeasureTheory Set
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Linear (cost Supported Recovers relative_spectral recovers)
open Corner.Mix (Admissible Together reading_tendsto reading_mono direction_support weight_direction)
open Read.Mix (direction norm_direction value gain)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N F P Q X Y : VonNeumannAlgebra H} {x y u v Ω : H}
    {S : ℕ → VonNeumannAlgebra H}

local notation "R" => Corner.Mix.reading

variable [TopologicalSpace.SeparableSpace H]

theorem recover_join (h : Matrices atTop S M) (P : VonNeumannAlgebra H) (x Ω : H) :
    Recovers (fun n => join P (S n)) (join P M) x Ω := by
  have hh : join P M ≤ limitHull (fun n => join P (S n)) := by
    refine join_le.mpr ⟨limitHull.eventual (.of_forall fun _ => le_join_left ..),?_⟩
    exact fun a ha => mem_limitHull.mpr (Set.subset_centralizer_centralizer
      (Approx.mono (h.recover a ha) (fun _ => le_join_right ..)))
  refine ⟨fun n => join_mono le_rfl (h.subset n),fun a ha => ?_⟩
  obtain ⟨b,_,hb,_,hv⟩ := limitHull.approx hh a ha
  exact ⟨b,hb,(hv x).1,(hv Ω).2⟩

theorem joint_tendsto (hf : Factor F) (hd : Apart F P) (h : Matrices atTop S P)
    (hΩ : ‖Ω‖ = 1) (hx : Admissible (join F P) x Ω) :
    Tendsto (fun n => joint F (S n) x Ω) atTop (𝓝 (joint F P x Ω)) :=
  (((Read.Mix.value_limit hf hd h x).add_const _).add
    (reading_tendsto (hx.mono hΩ (le_join_right ..)) hΩ (recovers h _ _))).sub
      (reading_tendsto hx hΩ (recover_join h F _ _))

theorem joint_sum (hf : Factor F) (hp : Approximable P) (hd : Apart F P)
    (he : Together (join F P) x y u v) (hΩ : ‖Ω‖ = 1)
    (hx : Admissible (join F P) x Ω) (hy : Admissible (join F P) y Ω)
    (hu : Admissible (join F P) u Ω) (hv : Admissible (join F P) v Ω) :
    joint F P x Ω + joint F P y Ω = joint F P u Ω + joint F P v Ω := by
  have : Nontrivial H := ⟨Ω,0,fun h => by simp [h] at hΩ⟩
  obtain ⟨S,h⟩ := hp
  have ht {z : H} (hz : Admissible (join F P) z Ω) := joint_tendsto hf hd h hΩ hz
  refine tendsto_nhds_unique_of_eventuallyEq ((ht hx).add (ht hy)) ((ht hu).add (ht hv)) ?_
  refine .of_forall fun n => ?_
  have hl := join_mono (le_refl F) (h.subset n)
  exact joint_factor hf (h.factor n) (hd.mono le_rfl (h.subset n))
    (he.mono hl) (hx.support.mono hl) (hy.support.mono hl) (hu.support.mono hl) (hv.support.mono hl)

/-- The corrected gain of a finite test F when the given algebra
increases from P to Q. -/
def test (F P Q : VonNeumannAlgebra H) (x Ω : H) : ℝ :=
  gain F P Q x + R Q x Ω + R (join P F) x Ω - R P x Ω - R (join Q F) x Ω

omit [TopologicalSpace.SeparableSpace H] in
theorem test_eq (F P Q : VonNeumannAlgebra H) (x Ω : H) :
    test F P Q x Ω = joint F Q x Ω - joint F P x Ω := by
  rw [test,Read.Mix.gain,joint,joint,join_comm P F,join_comm Q F]
  ring

theorem test_sum (hf : Factor F) (hp : Approximable P) (hq : Approximable Q)
    (hl : P ≤ Q) (hd : Apart Q F) (he : Together (join Q F) x y u v) (hΩ : ‖Ω‖ = 1)
    (hx : Admissible (join Q F) x Ω) (hy : Admissible (join Q F) y Ω)
    (hu : Admissible (join Q F) u Ω) (hv : Admissible (join Q F) v Ω) :
    test F P Q x Ω + test F P Q y Ω = test F P Q u Ω + test F P Q v Ω := by
  rw [join_comm Q F] at he hx hy hu hv
  have hi := join_mono (le_refl F) hl
  have ha := joint_sum hf hq hd.symm he hΩ hx hy hu hv
  have hb := joint_sum hf hp (hd.symm.mono le_rfl hl) (he.mono hi) hΩ (hx.mono hΩ hi)
    (hy.mono hΩ hi) (hu.mono hΩ hi) (hv.mono hΩ hi)
  simp only [test_eq]
  linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form
