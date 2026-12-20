module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLoopTrace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceLocal

/-! Reversing a finite loop is an admissible local replacement. Both
ends of every affected bond lie in the finite set of base sites. All
pairings and all second directions are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Loop

variable {ω : Network} {D : Finset Address} {p : Address}

theorem reverse_off (hc : CrossClosed D) (ω : Network) {e : LatticeBond}
    (he : e ∉ internalBonds (bases D)) : (reverse D ω).1 e = ω.1 e := by
  have hn (k : ℕ) : mask D (referenceAt e k) = false := by
    have h : referenceAt e k ∉ D := fun h => he (mem_internal.mpr
      ⟨Finset.mem_image.mpr ⟨_,h,rfl⟩,Finset.mem_image.mpr ⟨_,(hc _).mpr h,rfl⟩⟩)
    simp [mask,h]
  change turnTape (fun k => mask D (referenceAt e k)) (ω.1 e) = ω.1 e
  apply congrArg (Sigma.mk (β := Tape) (ω.1 e).1)
  funext j
  simp only [hn,Bool.false_eq_true,ite_false]

theorem reverse_second (ω : Network) (D : Finset Address) (e : LatticeBond)
    (j : Fin (ω.1 e).1) : (((reverse D ω).1 e).2 j).2 = ((ω.1 e).2 j).2 := by
  change (if mask D (referenceAt e j.val) then turn ((ω.1 e).2 j) else (ω.1 e).2 j).2 = _
  split <;> rfl

theorem isReplacement_reverse (he : trace ω p = (D : Set Address)) (hω : Admissible ω) :
    IsReplacement ω (reverse D ω) := by
  have hc := crossClosed_trace he
  have hh (q) : mask D (pairAddress ω.2 q) = mask D q := by
    have h := trace_partner ω p q
    rw [he] at h
    change pairAddress ω.2 q ∈ D ↔ q ∈ D at h
    simp only [mask,h]
  have hv : Valid (reverse D ω) :=
    valid_applyMask hω.1 (mask_cross hc) (fun _ q _ => hh q)
  refine ⟨⟨hv,?_⟩,bases D,fun _ h => reverse_off hc ω h,fun _ _ => rfl⟩
  intro x c
  have hR : reverseInbound (siteTape x (reverse D ω).1) = reverseInbound (siteTape x ω.1) := by
    funext j
    exact congrArg (fun b : Bool => if j.1.2 then b else !b)
      (reverse_second ω D (sideBond x j.1) j.2)
  have hs : (∑ j, sign (reverseInbound (siteTape x (reverse D ω).1) j)) =
      ∑ j, sign (reverseInbound (siteTape x ω.1) j) :=
    Finset.sum_congr rfl fun j _ => congrArg sign (congrFun hR j)
  have hd := (sum_reverseInbound (siteTape x (reverse D ω).1)).symm.trans
    (hs.trans (sum_reverseInbound (siteTape x ω.1)))
  rw [hω.2 x .red,hω.2 x .blue] at hd
  have ha := (balanced_iff_sum_zero _).mp (hv x).balanced
  rw [sum_inbound] at ha
  cases c <;> omega

end Loop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
