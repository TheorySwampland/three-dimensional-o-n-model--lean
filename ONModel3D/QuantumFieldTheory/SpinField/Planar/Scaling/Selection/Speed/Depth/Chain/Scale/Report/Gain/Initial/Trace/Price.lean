module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Source

/-! Uniform bounds for a fixed route. Each intermediate alphabet is fixed before the scale tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

structure Price where
  h : ℕ
  k : ℕ
  cap : ℝ
  cost : ℝ
  tolerance : ℝ
  level : ℝ
  drift : ℝ
  exceptional : ℝ

/-- Every letter exchange admits the same count, screening budget and exceptional mass. -/
structure Safe (ν : ProbabilityMeasure Ω) (w : Price) (F B : Type)
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] : Prop where
  one : (Fintype.card F:ℝ) * (2*w.cost) ≤ w.tolerance
  crowd : ∀ {z z' : Letters (F × B)}, Physical ν z → Physical ν z' →
    ∀ {M : Pair}, M.moment 2 ≤ w.drift → Near M z z' w.h →
    ∀ {T S}, Buffered T S w.h → (S.card:ℝ) ≤ w.cap →
      SparseAt z z' w.h T S w.level w.k w.exceptional

variable {ν : ProbabilityMeasure Ω} {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B]

def Paid (ν : ProbabilityMeasure Ω) (w : Price) :
    ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
      Route B F → Prop
  | _, _, _, _, _, @Route.last _ _ F _ _ _ _ _ => Safe ν w F B
  | _, _, _, _, _, @Route.next _ _ F C _ _ _ _ _ _ _ _ _ r => Safe ν w F C ∧ Paid ν w r

variable {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]

theorem eventually_paid {ι : Type} {l : Filter ι} {w : ι → Price} (r : Route B F)
    (h : ∀ (A C : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C],
      ∀ᶠ i in l, Safe ν (w i) A C) : ∀ᶠ i in l, Paid ν (w i) r := by
  induction r with
  | @last A _ _ _ _ _ => exact h A B
  | @next A C _ _ _ _ _ _ _ _ _ _ ih => exact (h A C).and ih

theorem Safe.full {w : Price} (hc : (Fintype.card F:ℝ) * (2*w.cost) ≤ w.tolerance)
    (hk : w.cap ≤ w.k) (he : 0 ≤ w.exceptional) : Safe ν w F B := by
  refine ⟨hc,?_⟩
  intro z z' _ _ M _ _ T S h h' J hJ
  have ht : T.card ≤ w.k := (card_le_card h.subset).trans (Nat.cast_le.mp (h'.trans hk))
  exact (risk_mono (fun _ _ hx => lt_of_le_of_lt ht hx)).trans
    ((SparseAt.full z z' w.h T S w.level J hJ).trans he)

theorem Buffered.split {T S : Finset Site} {h g : ℕ} (hg : Buffered T S (g+h)) :
    ∃ U : Finset Site, Buffered T U h ∧ Buffered U S g := by
  refine ⟨T.biUnion (window h),fun i hi j hj => mem_biUnion.mpr ⟨i,hi,hj⟩,?_⟩
  intro j hj k hk
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  refine hg i hi (window_iff.mpr (Critical.mem_box_norm.mpr ?_))
  have h₁ := Critical.mem_box_norm.mp (window_iff.mp hj)
  have h₂ := Critical.mem_box_norm.mp (window_iff.mp hk)
  rw [Nat.cast_add,add_comm (g:ℝ),show -i + k = (-i + j) + (-j + k) by abel]
  exact (norm_add_le ..).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
