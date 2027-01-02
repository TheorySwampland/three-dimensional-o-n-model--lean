module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common cost for all words in one inserted arm. The unbounded clock uses the octave of the actual sphere, before passing to the index of the inner sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Hulled)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [MeasurableSpace ι] {F : Frame κ}

abbrev Face (ι : Type) := ℤ × ℕ × Hulled × ι

def place (b : Face ι) : Frame.Place 1 × ℕ := (Flow.Room.tag b.2.2.1,b.2.1)

theorem measurable_place (ι : Type) [MeasurableSpace ι] : Measurable (place (ι := ι)) := by
  have h : Measurable fun b : Face ι => b.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ((measurable_fst.comp h).prodMk ((measurable_snd.comp h).prodMk measurable_const)).prodMk
    (measurable_fst.comp measurable_snd)

def cost (F : Frame κ) (b : Face ι) :=
  1 + |(b.1:ℝ)| + Time.extent F b.2.2.1 + (b.2.1:ℝ)

theorem measurable_cost (F : Frame κ) (ι : Type) [MeasurableSpace ι] :
    Measurable (cost F (ι := ι)) :=
  ((measurable_const.add ((measurable_of_countable (fun a : ℤ => |(a:ℝ)|)).comp
    measurable_fst)).add ((Time.measurable_extent F).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).add
        ((measurable_from_nat (f := fun n => (n:ℝ))).comp (measurable_fst.comp measurable_snd))

def clock (F : Frame κ) (b : Face ι) :=
  b.1 + Time.index F.long (F.octave b.2.2.1.2.2.val) b.2.1

theorem measurable_clock (F : Frame κ) (ι : Type) [MeasurableSpace ι] :
    Measurable (clock F (ι := ι)) := by
  have h : Measurable (fun b : Face ι => F.octave b.2.2.1.2.2.val) :=
    (Time.measurable_phase F 1).comp (measurable_fst.comp (measurable_place ι))
  exact measurable_fst.add ((measurable_of_countable
    (fun p : ℤ × ℕ => Time.index F.long p.1 p.2)).comp
      (h.prodMk (measurable_fst.comp measurable_snd)))

def Controlled (F : Frame κ) (g : Face ι → ℤ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ b, |(g b:ℝ)| ≤ D * cost F b

omit [MeasurableSpace ι] in
theorem controlled {c : ℝ} (hc : 0 ≤ c) {g : Face ι → ℤ}
    (hg : ∀ b, |(g b:ℝ)| * log F.period ≤
      c + Time.extent F b.2.2.1 + ((b.2.1:ℝ)+1)*log F.ratio.val +
        (1 + |(b.1:ℝ)|) * log F.period) :
    Controlled F g := by
  have h₀ := Real.log_pos F.period_gt
  have h₁ := Real.log_nonneg F.ratio_ge
  refine ⟨(c+1+log F.ratio.val+log F.period)/log F.period,
    div_pos (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hc zero_le_one) h₁) h₀) h₀,fun b => ?_⟩
  apply le_of_mul_le_mul_right _ h₀
  rw [mul_right_comm (_ / _),div_mul_cancel₀ _ h₀.ne']
  have h₂ : 0 ≤ Time.extent F b.2.2.1 := Time.height_nonneg _ _
  have h₃ := abs_nonneg (b.1:ℝ)
  have h₄ := Nat.cast_nonneg (α := ℝ) b.2.1
  have h₅ : 1 ≤ cost F b := by unfold cost; linarith
  have h₆ : Time.extent F b.2.2.1 ≤ cost F b := by unfold cost; linarith
  have h₇ : (b.2.1:ℝ)+1 ≤ cost F b := by unfold cost; linarith
  have h₈ : 1 + |(b.1:ℝ)| ≤ cost F b := by unfold cost; linarith
  exact (hg b).trans (by linarith only [le_mul_of_one_le_right hc h₅,h₆,
    mul_le_mul_of_nonneg_right h₇ h₁,mul_le_mul_of_nonneg_right h₈ h₀.le])

omit [MeasurableSpace ι] in
theorem clock_control (F : Frame κ) (ι : Type) : Controlled F (clock F (ι := ι)) := by
  refine controlled (c := 0) le_rfl fun b => ?_
  have h := Time.octave_cost F (F.long*(b.2.1+1)) b.2.2.1.2.2.val
  have hp : |log b.2.2.1.2.2.val| ≤ Time.extent F b.2.2.1 := Time.fits_pad _ _ _
  rw [clock,Time.index,Int.cast_add]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.log_pos F.period_gt).le).trans ?_
  rw [Frame.ratio,Real.log_pow]
  have ht : ((F.long*(b.2.1+1) : ℕ):ℝ) = F.long*((b.2.1:ℝ)+1) := by simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [ht] at h
  linarith only [h,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
