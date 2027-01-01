module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Divide

/-! Separate a finite real spectrum without a choice of coordinates.
All iterates retain their original multiplicities on their own side
of the cut. A root on the cut is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_zero kill_sub kill_smul kill_map)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem separate_roots (r : ℝ) {l : List ℝ} {x : ℕ → E}
    (hl : ∀ c ∈ l, 0 ≤ c) (hx : kill l x = 0) :
    ∃ (s f : List ℝ) (v : ℕ → E), (∀ c ∈ s, r ≤ c) ∧ (∀ c ∈ f, 0 ≤ c ∧ c < r) ∧
      kill s (x-v) = 0 ∧ kill f v = 0 := by
  induction l generalizing x with
  | nil =>
    change x = 0 at hx
    subst x
    exact ⟨[],[],0,by simp,by simp,by rw [sub_zero]; rfl,rfl⟩
  | cons c l ih =>
    obtain ⟨s,f,v,hs,hf,hu,hv⟩ :=
      ih (x := diff c x) (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hx
    rcases le_or_gt r c with hc | hc
    · obtain ⟨w,hw,hk⟩ := solve_shift (a := c)
        (fun a ha => ((hf a ha).2.trans_le hc).ne) hv
      refine ⟨c::s,f,w,?_,hf,?_,hk⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact hc
        · exact hs a h
      · rw [kill,diff_sub,hw]
        exact hu
    · obtain ⟨w,hw,hk⟩ := solve_shift (a := c)
        (fun a ha => (hc.trans_le (hs a ha)).ne') hu
      refine ⟨s,c::f,x-w,hs,?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact ⟨hl _ List.mem_cons_self,hc⟩
        · exact hf a h
      · rwa [sub_sub_cancel]
      · rw [kill,diff_sub,hw,sub_sub_cancel]
        exact hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
