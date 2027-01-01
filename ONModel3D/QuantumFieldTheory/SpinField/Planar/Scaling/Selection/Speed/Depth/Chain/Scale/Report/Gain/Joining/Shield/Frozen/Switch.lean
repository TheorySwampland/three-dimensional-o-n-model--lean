module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Atomic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Sum

/-! A single simultaneous identity on actual words is enough to move the upper row through the marked test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Fair (SlotIndex append Valid)
variable {j k : ℕ} {L : Finset SlotIndex}

open Slot (Mass)
open Turn.Draw (Marked Mark choices mem_choices Choice assemble)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Packet)
variable {q H δ : ℝ} {m a : ℕ} {S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (P : Mass F u →L[ℝ] Mass F u)
    {x : ℕ → Bundle.Activity F u r} {J : Finset SlotIndex → View F u r → ℝ}

def rowAt (q : ℝ) (x : ℕ → Bundle.Activity F u r) : View F u r :=
  fun i => line q (x (i.1-1)) i.2

theorem put_row (q : ℝ) (x : ℕ → Bundle.Activity F u r) (j : ℕ) :
    put (rowAt q x) (j+1) (line q (x j)) = rowAt q x := by
  funext i
  obtain ⟨k,X⟩ := i
  by_cases h : k = j+1
  · subst k
    rw [put_self,rowAt,Nat.add_sub_cancel]
  exact put_other _ _ _ h

def OnWords (J : Finset SlotIndex → View F u r → ℝ)
    (L : Finset SlotIndex) (j : ℕ) (V T S : Finset (Finset Site)) : Prop :=
  ∀ (c : Choice m H S T) p w,
    J (append (append L j V) (j+1) T)
      (put (put (atoms η p) (j+1) (points η w)) (j+2) (rows g η P c (points η w))) =
    J (append L j (V ∪ assemble c)) (put (atoms η p) (j+1) (points η w))

theorem switch (hP : Stable P) (hl : Fresh L (j+1)) (hh : Fresh L (j+2))
    (hs : ∀ X ∈ T, line q (x (j+1)) X = ∑ i : ↥(choices m H S X),
      Turn.Draw.selected g η q (Bundle.duplicate F u r P (x j)) i)
    (hT : Packet H T) (hV : ∀ c : Choice m H S T, Disjoint V (assemble c))
    (hf : Indexed (append (append L j V) (j+1) T) (J (append (append L j V) (j+1) T)))
    (hk : ∀ c : Choice m H S T, Indexed (append L j (V ∪ assemble c))
      (J (append L j (V ∪ assemble c))))
    (he : OnWords g η P J L j V T S) :
    (J (append (append L j V) (j+1) T) (rowAt q x) : ℂ) =
      ∑ c : Choice m H S T, Turn.Draw.cost c •
        (J (append L j (V ∪ assemble c)) (rowAt q x) : ℂ) := by
  let z := rowAt q x
  have ht := transfer g η P (x := x j) (y := x (j+1)) (q := q) hP hs hT hV
    (hf.pair hl hh z) (k := fun c y => J (append L j (V ∪ assemble c)) (put z (j+1) y))
    (fun c => (hk c).test hl z) (by
      intro c w
      have h₁ := (hf.hold (hh.append (by omega)) (rows g η P c (points η w))).hold hl
        (points η w)
      have h₂ := (hk c).hold hl (points η w)
      exact congrFun (Indexed.ext η h₁ h₂ (fun p => he c p w)) z)
  simp only [z,put_row] at ht
  rw [ht,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul,Complex.real_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
