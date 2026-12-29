module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.RectangleCollar
public import UniqueCFT.Entropy.Pulse.NotchSeam
import Mathlib.Tactic.Linarith

/-! The boundary of a finite union of square windows is removable. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Set UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open Contact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H}

private def offLine (l : Bool × ℝ) : Set ℂ :=
  {z | (if l.1 then z.re else z.im) ≠ l.2}

private def offLines (J : Finset (Bool × ℝ)) : Set ℂ :=
  {z | ∀ l ∈ J, z ∈ offLine l}

private theorem offLine_open (l : Bool × ℝ) : IsOpen (offLine l) := by
  rcases l with ⟨b,t⟩
  cases b
  · exact isOpen_ne_fun Complex.continuous_im continuous_const
  · exact isOpen_ne_fun Complex.continuous_re continuous_const

private theorem offLines_open (J : Finset (Bool × ℝ)) : IsOpen (offLines J) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [offLines]
  | @insert l J _ ih =>
    have he : offLines (insert l J) = offLine l ∩ offLines J := by
      ext z
      change (∀ j ∈ insert l J, z ∈ offLine j) ↔ z ∈ offLine l ∧ ∀ j ∈ J, z ∈ offLine j
      rw [Finset.forall_mem_insert]
    rw [he]
    exact (offLine_open l).inter ih

private theorem erase_line (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    {A : Set ℂ} (ho : IsOpen A) (l : Bool × ℝ) :
    planeNet N A ≤ planeNet N (A ∩ offLine l) := by
  let x : ℝ := if l.1 then 1 else 0
  let y : ℝ := if l.1 then 0 else 1
  have hEq (z : ℂ) : z ∈ offLine l ↔ x*z.re+y*z.im-l.2 ≠ 0 := by
    rcases l with ⟨b,t⟩
    cases b <;> simp [offLine,x,y,sub_eq_zero]
  have hn : ¬ ∀ z : ℂ, x*z.re+y*z.im + -l.2 = 0 := by
    intro h
    have h₀ := h 0
    have h₁ := h (if l.1 then (1 : ℂ) else Complex.I)
    rcases l with ⟨b,t⟩
    cases b <;> simp [x,y] at h₀ h₁ <;> linarith only [h₀,h₁]
  have hb : IsOpen (A ∩ offLine l) := ho.inter (offLine_open l)
  rw [planeNet_open _ ho,planeNet_open _ hb]
  apply Scale.affine_line hr hh hn ho
  intro z hz hne
  refine ⟨_,isOpen_develop hb,?_,le_rfl⟩
  change z ∈ plane ⁻¹' develop _
  rw [plane_develop]
  exact ⟨hz,(hEq z).mpr (by simpa only [sub_eq_add_neg] using hne)⟩

private theorem erase_lines (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    (J : Finset (Bool × ℝ)) {A : Set ℂ} (ho : IsOpen A) :
    planeNet N A ≤ planeNet N (A ∩ offLines J) := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty => simp [offLines]
  | @insert l J _ ih =>
    refine (erase_line hr hh ho l).trans ((ih (ho.inter (offLine_open l))).trans
      (planeNet_monotone _ ?_))
    rintro z ⟨⟨hz,hl⟩,hJ⟩
    refine ⟨hz,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hl
    exact hJ j hj

open Classical in
private def gridLines (S : Finset ℂ) (r : ℝ) : Finset (Bool × ℝ) :=
  S.biUnion fun z => {(true,z.re-r),(true,z.re+r),(false,z.im-r),(false,z.im+r)}

private theorem strict_coordinate {t c r : ℝ} (h : |t-c| ≤ r)
    (h₁ : t ≠ c-r) (h₂ : t ≠ c+r) : |t-c| < r := by
  rw [abs_lt]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact ⟨hl.lt_of_ne (fun he => h₁ (by linarith only [he])),
    hu.lt_of_ne (fun he => h₂ (by linarith only [he]))⟩

private theorem off_boundary {S : Finset ℂ} {r : ℝ} {z : ℂ}
    (hz : z ∈ offLines (gridLines S r)) :
    z ∈ squareUnion S r ∪ (closure (squareUnion S r))ᶜ := by
  classical
  by_cases hc : z ∈ closure (squareUnion S r)
  · left
    unfold squareUnion at hc ⊢
    rw [Finset.closure_biUnion] at hc
    obtain ⟨w,hw,hc⟩ := mem_iUnion₂.mp hc
    have hb : closure (openSquare w r) ⊆ {z | |z.re-w.re| ≤ r ∧ |z.im-w.im| ≤ r} :=
      closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
        ((isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
          (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const))
    obtain ⟨hRe,hIm⟩ := hb hc
    have h₁ := hz (true,w.re-r) (Finset.mem_biUnion.mpr ⟨w,hw,by simp⟩)
    have h₂ := hz (true,w.re+r) (Finset.mem_biUnion.mpr ⟨w,hw,by simp⟩)
    have h₃ := hz (false,w.im-r) (Finset.mem_biUnion.mpr ⟨w,hw,by simp⟩)
    have h₄ := hz (false,w.im+r) (Finset.mem_biUnion.mpr ⟨w,hw,by simp⟩)
    exact mem_iUnion₂.mpr ⟨w,hw,strict_coordinate hRe h₁ h₂,strict_coordinate hIm h₃ h₄⟩
  exact Or.inr hc

/-- The finite straight boundary lines do not contribute to the generated algebra. -/
theorem squareUnion_generation (hr : PlanarRigid Ω (planeNet N))
    (hh : HorizontalRemoval N) (S : Finset ℂ) (r : ℝ) :
    planeNet N univ ≤
      join (planeNet N (squareUnion S r)) (planeNet N (closure (squareUnion S r))ᶜ) := by
  refine (erase_lines hr hh (gridLines S r) isOpen_univ).trans ?_
  exact hh.join (t := 0) (isOpen_univ.inter (offLines_open _)) (squareUnion_open S r)
    isClosed_closure.isOpen_compl (fun _ hz _ => off_boundary hz.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
