module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Alarm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Local

/-! The full-lattice versions of the alarm and fault tests on the measured letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open Finset Reference
open Recovery.Letter (Word)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [MeasurableSpace A] {p q : Letters A} {K m R : ℕ}
    {b b' : Bands K} {j : Fin (K^2+1)} {e : Bool × Bool}
    {T : Word A m → ℝ} {θ δ η η' : ℝ}

def spot (m : ℕ) (w : Site → A) (i : Site) : Word A m :=
  (box m).restrict (Reference.shift i w)

def ratio (p q : Letters A) (m : ℕ) (y : Word A m) : ℝ :=
  Real.log (entries p (box m) y / entries q (box m) y)

/-- The clump test as a function on the unbounded letter lattice. -/
def signal (p q : Letters A) (T : Word A m → ℝ) (θ δ η : ℝ)
    (b : Bands K) (j : Fin (K^2+1)) (e : Bool × Bool) (w : Site → A) : ℝ :=
  if alarm (ratio p q m ∘ spot m w) (T ∘ spot m w) θ δ η b 0 j e then 1 else 0

/-- A single bad ratio or signed statistic. -/
def failure (p q : Letters A) (T : Word A m → ℝ) (θ δ : ℝ) (w : Site → A) : ℝ :=
  if badPoint (ratio p q m ∘ spot m w) (T ∘ spot m w) θ δ 0 then 1 else 0

theorem flag_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1:ℝ) else 0) = if Q then 1 else 0 :=
  ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

theorem signal_reads : Reads (box (b.edge j + m)) (signal p q T θ δ η b j e) := by
  refine ⟨?_,fun _ => by unfold signal; split <;> simp, fun _ => by unfold signal; split <;> simp⟩
  intro w v h
  have hs (i : Site) (hi : i ∈ box (b.edge j)) : spot m w i = spot m v i :=
    funext fun x => h (i+x.val) (Carrier.translated_box_mem hi
      ((StatisticalMechanics.mem_move i x.val).mpr x.property))
  unfold signal
  refine flag_congr (alarm_map (Equiv.refl _) rfl ?_ ?_ ?_)
  · intro n i
    rw [Wall.zero_box]
    rfl
  · exact fun i hi => congrArg (ratio p q m) (hs i hi)
  · exact fun i hi => congrArg T (hs i hi)

theorem failure_reads : Reads (box m) (failure p q T θ δ) := by
  refine ⟨?_,fun _ => by unfold failure; split <;> simp, fun _ => by unfold failure; split <;> simp⟩
  intro w v h
  have hs : spot m w 0 = spot m v 0 := funext fun x =>
    h (0+x.val) (by simp)
  unfold failure
  refine flag_congr ?_
  simp only [badPoint,Function.comp_apply,hs]

theorem signal_mono (hc : b.core j = b'.core j) (he : b.edge j ≤ b'.edge j)
    (ht : η ≤ η') (w : Site → A) : signal p q T θ δ η' b' j e w ≤ signal p q T θ δ η b j e w := by
  unfold signal
  split
  next h => rw [ite_eq_left (alarm_mono hc he ht h)]
  split <;> simp

omit [MeasurableSpace A] in
theorem spot_shift (z i : Site) (w : Site → A) : spot m (Reference.shift z w) i = spot m w (z+i) :=
  funext fun x => congrArg w (add_assoc z i x.val).symm

variable [Nonempty A] {z : Site}

theorem signal_represents (h : moveBox z (box (b.edge j + m)) ⊆ box R) :
    Represents (flag (occurs p q T θ δ η b z j e : Set (Word A R)))
      (signal p q T θ δ η b j e ∘ Reference.shift z) := by
  intro w
  have hs (i : Site) (hi : i ∈ box (b.edge j)) :
      slice (z+i) m ((box R).restrict w) = spot m (Reference.shift z w) i := by
    rw [spot_shift]
    refine slice_shift ?_ w
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_map.mp hx
    change z+i+y = x at he
    rw [← he,add_assoc]
    exact h ((StatisticalMechanics.mem_move z _).mpr
      (Carrier.translated_box_mem hi ((StatisticalMechanics.mem_move i _).mpr hy)))
  rw [flag,Function.comp_apply,signal]
  refine flag_congr ?_
  change alarm (logAt p q m ((box R).restrict w))
    (fun i => T (slice i m ((box R).restrict w))) θ δ η b z j e ↔ _
  exact alarm_map (Equiv.addLeft z) (add_zero _)
    (fun _ i => (StatisticalMechanics.mem_move z i).symm)
    (fun i hi => congrArg (ratio p q m) (hs i hi)) (fun i hi => congrArg T (hs i hi))

theorem failure_represents (h : moveBox z (box m) ⊆ box R) :
    Represents (flag (fault p q T θ δ z : Set (Word A R)))
      (failure p q T θ δ ∘ Reference.shift z) := by
  intro w
  have hs : slice z m ((box R).restrict w) = spot m (Reference.shift z w) 0 := by
    rw [spot_shift,add_zero]
    exact slice_shift h w
  rw [flag,Function.comp_apply,failure]
  refine flag_congr ?_
  simp only [fault,Set.mem_ofPred_eq,badPoint,Function.comp_apply,logAt,hs,ratio]

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
