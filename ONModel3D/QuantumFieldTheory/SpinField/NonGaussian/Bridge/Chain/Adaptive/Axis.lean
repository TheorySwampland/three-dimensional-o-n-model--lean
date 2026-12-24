module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Owed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Good
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! Pads on the axis. The window of a site is its two neighbours on the axis at
distance 2^j. At an intact site the window carries one axial unit, so at a site
whose window keeps half of its mass one of the two neighbours keeps a quarter of
the unit, and that neighbour is the pad. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Relative
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}

/-- The step of the pads on the axis. -/
def axisStep (j : ℕ) : Site := Pi.single 0 ((2:ℤ)^j)

/-- The two neighbours on the axis at distance 2^j. -/
def axisWindow (Λ : Finset Site) (j : ℕ) (x : ↥Λ) : Finset ↥Λ :=
  Finset.univ.filter fun z => z.val = x.val + axisStep j ∨ z.val = x.val - axisStep j

theorem axisWindow_symm (j : ℕ) (x z : ↥Λ) : z ∈ axisWindow Λ j x → x ∈ axisWindow Λ j z := by
  simp only [axisWindow,Finset.mem_filter,Finset.mem_univ,true_and]
  rintro (h | h)
  · right; rw [h]; abel
  · left; rw [h]; abel

theorem axisStep_norm (j : ℕ) : ‖axisStep j‖ = (2:ℝ)^j := by
  rw [axisStep,Pi.norm_single,Int.norm_eq_abs]
  push_cast
  rw [abs_of_pos (by positivity)]

theorem axisStep_ne (j : ℕ) : axisStep j ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [axisStep] at this

theorem axisWindow_eq (h0 : (0:Site) ∈ Λ) {j : ℕ} {x : ↥Λ} (hp : x.val + axisStep j ∈ Λ)
    (hm : x.val - axisStep j ∈ Λ) :
    axisWindow Λ j x = {retract h0 (x.val + axisStep j),retract h0 (x.val - axisStep j)} := by
  ext z
  simp only [axisWindow,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left; exact Subtype.ext (by rw [h,retract_val h0 hp])
    · right; exact Subtype.ext (by rw [h,retract_val h0 hm])
  · rintro (h | h)
    · left; rw [h,retract_val h0 hp]
    · right; rw [h,retract_val h0 hm]

theorem axisWindow_card (j : ℕ) (x : ↥Λ) (h0 : (0:Site) ∈ Λ) : ((axisWindow Λ j x).card : ℝ) ≤ 2 := by
  have hs : axisWindow Λ j x ⊆ {retract h0 (x.val + axisStep j),retract h0 (x.val - axisStep j)} := by
    intro z hz
    simp only [axisWindow,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases hz with h | h
    · left; exact Subtype.ext (by rw [h,retract_val h0 (h ▸ z.property)])
    · right; exact Subtype.ext (by rw [h,retract_val h0 (h ▸ z.property)])
  exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

/-- The pad of a site: the neighbour on the axis which keeps a quarter of the unit. -/
def axisPad (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ↥Λ → ℝ) (h0 : (0:Site) ∈ Λ)
    (j : ℕ) (x : Site) : Site :=
  if axial ν (2^j) / 4 ≤ response (freeGraph betaChi_pos.le Λ) r (retract h0 x)
    (retract h0 (x + axisStep j)) then x + axisStep j else x - axisStep j

/-- At an intact site the axis window carries one axial unit. -/
theorem axis_around (hν : IsFreeBoundaryState betaChi ν) (h0 : (0:Site) ∈ Λ) {q : ↥Λ → ℝ}
    {D : Finset ↥Λ} (hpr : Pristine ν q D) {j : ℕ} {x : ↥Λ} (hxD : x ∈ D)
    (hp : x.val + axisStep j ∈ points D) (hm : x.val - axisStep j ∈ points D) :
    axial ν (2^j) ≤ around (freeGraph betaChi_pos.le Λ) (axisWindow Λ j) q x := by
  set G := freeGraph betaChi_pos.le Λ
  have hpΛ := points_mem hp
  have hmΛ := points_mem hm
  have hne : retract h0 (x.val + axisStep j) ≠ retract h0 (x.val - axisStep j) := by
    intro h
    have h1 := congrArg Subtype.val h
    rw [retract_val h0 hpΛ,retract_val h0 hmΛ] at h1
    have h2 := congrFun h1 0
    rw [Pi.add_apply,Pi.sub_apply] at h2
    simp only [axisStep,Pi.single_eq_same] at h2
    have : (0:ℤ) < 2^j := by positivity
    linarith
  rw [around,axisWindow_eq h0 hpΛ hmΛ,Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
  have hlow (z : ↥Λ) (hz : z.val - x.val = axisStep j ∨ x.val - z.val = axisStep j) (hzD : z ∈ D) :
      axial ν (2^j) / 2 ≤ response G q x z := by
    refine le_trans (le_of_eq ?_) (hpr.lower x hxD z hzD)
    have ht : twoPoint ν (x.val - z.val) = axial ν (2^j) := by
      rcases hz with h | h
      · rw [show x.val - z.val = -(axisStep j) by rw [← h]; abel,
          Threshold.twoPoint_neg hν]
        simp [axisStep,Threshold.axial]
      · rw [h]; simp [axisStep,Threshold.axial]
    rw [ht]
  have h1 := hlow _ (.inl (by rw [retract_val h0 hpΛ]; abel)) (in_set h0 hp)
  have h2 := hlow _ (.inr (by rw [retract_val h0 hmΛ]; abel)) (in_set h0 hm)
  linarith

/-- The sites whose axis window keeps half of its mass have good pads. -/
theorem goodPads_of_good (hν : IsFreeBoundaryState betaChi ν) (h0 : (0:Site) ∈ Λ)
    {q r : ↥Λ → ℝ} {D A : Finset ↥Λ} (hpr : Pristine ν q D) {j : ℕ}
    (hA : ∀ x ∈ A, x ∈ D ∧ x.val + axisStep j ∈ points D ∧ x.val - axisStep j ∈ points D ∧
      x ∈ good (freeGraph betaChi_pos.le Λ) (axisWindow Λ j) q r) :
    GoodPads ν r h0 A (axisPad ν r h0 j) j := by
  intro x hx
  obtain ⟨hxD,hp,hm,hg⟩ := hA x hx
  set G := freeGraph betaChi_pos.le Λ
  have hpΛ := points_mem hp
  have hmΛ := points_mem hm
  set zp := retract h0 (x.val + axisStep j)
  set zm := retract h0 (x.val - axisStep j)
  have hne : zp ≠ zm := by
    intro h
    have h1 := congrArg Subtype.val h
    rw [retract_val h0 hpΛ,retract_val h0 hmΛ] at h1
    have h2 := congrFun h1 0
    rw [Pi.add_apply,Pi.sub_apply] at h2
    simp only [axisStep,Pi.single_eq_same] at h2
    have : (0:ℤ) < 2^j := by positivity
    linarith
  have hwin := axisWindow_eq h0 hpΛ hmΛ (j := j) (x := x)
  have hsum (s : ↥Λ → ℝ) : around G (axisWindow Λ j) s x = response G s x zp + response G s x zm := by
    rw [around,hwin,Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
  have hq := axis_around hν h0 hpr hxD hp hm
  have hr : axial ν (2^j) / 2 ≤ response G r x zp + response G r x zm := by
    rw [← hsum]
    have : around G (axisWindow Λ j) q x ≤ 2 * around G (axisWindow Λ j) r x := hg
    linarith
  have hxr : retract h0 x.val = x := Subtype.ext (retract_val h0 x.property)
  unfold axisPad
  rw [hxr]
  split_ifs with hc
  · exact ⟨hpΛ,by rw [add_sub_cancel_left,axisStep_norm],hc⟩
  · refine ⟨hmΛ,by rw [sub_sub_cancel_left,norm_neg,axisStep_norm],?_⟩
    push Not at hc
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
