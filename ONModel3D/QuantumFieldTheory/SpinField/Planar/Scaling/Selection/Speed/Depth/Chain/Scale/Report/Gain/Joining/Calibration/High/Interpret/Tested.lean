module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Positive

/-! Every finite renewal is dual to a bounded measurable operator.
Point identities for its readings therefore extend to all normal inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret

open Network Network.Flow Finset
open Network.Flow.Slot (Mass Room Local)
open Network.Flow.Joint.Change (exterior exterior_apply)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial

variable {κ : Type} [Fintype κ] {F : Frame κ} {a γ u : ℝ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables) (x : Table.Map F.Tone)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

theorem tested_exterior (P : V →L[ℝ] ℝ) :
    Tested (fun z => P (exterior F h o x z)) := by
  have he : exterior F h o x = Slot.outer h.fit.one h.upper η o x := by
    ext z i
    rw [exterior_apply,Slot.outer_apply,Slot.row,_root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Normal.outer h o x P

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (p : Slot.Placement F u) (D : (κ → ℝ) →L[ℝ] κ → ℝ)

local notation "R" => renewal (fun j => a • h.advance j) (p.column η) D (exterior F h o x)

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem tested_renewal (n : ℕ) (P : E →L[ℝ] ℝ) (hp : Tested P) :
    Tested (fun z => P (R n z)) := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    cases n with
    | zero => rw [renewal]; exact hp
    | succ n =>
      rw [renewal]
      simp only [_root_.add_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply,map_add,map_sum]
      refine Tested.add ?_ ?_
      · obtain ⟨L,hL⟩ := hp
        simp only [_root_.smul_apply,map_smul,smul_eq_mul,hL]
        exact (Normal.advance h n L).mul _
      have ht (s : Finset ℕ) (hs : s ⊆ range n) :
          Tested (fun z => ∑ j ∈ s, P ((a • h.advance j)
            (p.column η (D (exterior F h o x (R (n-j) z)))))) := by
        induction s using Finset.induction_on with
        | empty => simp only [sum_empty]; exact Tested.zero
        | @insert j s hj ihs =>
          simp only [sum_insert hj]
          refine Tested.add ?_ (ihs fun i hi => hs (mem_insert_of_mem hi))
          let L := ((P.comp (a • h.advance j)).comp (p.column η)).comp D
          exact ih (n-j) (by omega) (L.comp (exterior F h o x)) (tested_exterior h o x L)
      exact ht _ (Subset.refl _)

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem tested_raw (n : ℕ) (P : E →L[ℝ] ℝ) (hp : Tested P) :
    Tested (fun z => P (raw h p a D (exterior F h o x) n z)) := by
  simp only [raw,_root_.smul_apply,map_smul,smul_eq_mul]
  exact (tested_renewal h o x p D n P hp).mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret
end
