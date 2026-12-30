module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Signal

/-! Single-site estimates give the rough upper bound for every alarm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open Finset MeasureTheory Reference
open Recovery.Letter (Word)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [MeasurableSpace A] {p q P : Letters A}
    {K m n R : ℕ} {b : Bands K} {j : Fin (K^2+1)} {e : Bool × Bool}
    {T : Word A m → ℝ} {θ δ η d : ℝ}

def Rare (P p q : Letters A) (T : Word A m → ℝ) (θ d : ℝ) : Prop :=
  ∀ i : Site, P.toMeasure.real (cylinder (moveBox i (box m))
    (Clump.badAt p q m T θ (Real.sqrt d) i)) ≤ d^(3/8:ℝ)

theorem signal_le (hδ : ((box (b.core j)).card:ℝ)*δ ≤ η) (w : Site → A) :
    signal p q T θ δ η b j e w ≤
      ∑ i ∈ box (b.core j), failure p q T θ δ (Reference.shift i w) := by
  have hn (i) (_ : i ∈ box (b.core j)) : 0 ≤ failure p q T θ δ (Reference.shift i w) :=
    failure_reads.pos _
  unfold signal
  split
  next h =>
    obtain ⟨i,hi,hh⟩ := alarm_fault hδ h
    refine le_trans ?_ (single_le_sum hn hi)
    unfold failure
    refine (ite_eq_left ?_).symm.le
    simp only [badPoint,Function.comp_apply,spot_shift,add_zero]
    exact hh
  exact sum_nonneg hn

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

theorem Rare.failure_mean (h : Rare P p q T θ d) (i : Site) :
    expect P (failure p q T θ (Real.sqrt d) ∘ Reference.shift i) ≤ d^(3/8:ℝ) := by
  obtain ⟨n,hn⟩ := (StatisticalMechanics.eventually_subset_box ({i} : Finset Site)).exists
  have hi := hn (mem_singleton_self i)
  have hs : moveBox i (box m) ⊆ box (n+m) := fun _ hx => Carrier.translated_box_mem hi hx
  rw [← (failure_represents hs).chance_eq, chance_fault P hi le_rfl]
  exact h i

theorem Reads.expect_shift {V : Finset Site} {f : (Site → A) → ℝ} (hf : Reads V f)
    (hp : Homogeneous P) (z : Site) :
    expect P (f ∘ Reference.shift z) = expect P f := by
  have hmap : P.toMeasure.map (Reference.shift z) = P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hp z)
  have hi := integral_map (μ := P.toMeasure) (measurable_shift z).aemeasurable
    (Carrier.Spin.word_measurable hf.support).aestronglyMeasurable
  rw [hmap] at hi
  exact hi.symm

theorem Rare.signal_mean (h : Rare P p q T θ d)
    (hδ : ((box (b.core j)).card:ℝ)*Real.sqrt d ≤ η) :
    expect P (signal p q T θ (Real.sqrt d) η b j e) ≤
      ((box (b.core j)).card:ℝ)*d^(3/8:ℝ) := by
  let I := box (b.core j)
  let f := failure p q T θ (Real.sqrt d)
  have hf : Reads (box m) f := failure_reads
  have hi (z : Site) (_ : z ∈ I) :
      Integrable (fun w => f (Reference.shift z w)) P.toMeasure :=
    Carrier.Spin.word_integrable (hf.shift z).support _
  have hs : Reads (box (b.edge j + m)) (signal p q T θ (Real.sqrt d) η b j e) := signal_reads
  unfold expect
  refine (integral_mono (Carrier.Spin.word_integrable hs.support _)
    (integrable_finsetSum _ hi) (signal_le hδ)).trans ?_
  rw [integral_finsetSum _ hi]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => h.failure_mean i)).trans_eq (nsmul_eq_mul _ _)

theorem Rare.fault_cost (h : Rare P p q T θ d) {i : Site} (hi : i ∈ box n) (hr : n + m ≤ R) :
    chance P (box R) (fault p q T θ (Real.sqrt d) i) ≤ d^(3/8:ℝ) := by
  rw [chance_fault P hi hr]
  exact h i

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
