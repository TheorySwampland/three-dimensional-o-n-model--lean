module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Root

/-! A nontrivial logarithmic subgroup closed under halving has no
least positive element. Its scalar orbit tests therefore determine
all positive times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter Function Real
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (RegularHeat)
open Delete.Exterior (Motion System)
open Cross.Ratio (step Meet)

theorem dense_half {S : AddSubgroup ℝ} (ht : log 2 ∈ S)
    (hh : ∀ a ∈ S, 0 < a → a/2 ∈ S) : Dense (S : Set ℝ) := by
  apply AddSubgroup.dense_of_no_min
  · intro he
    rw [he,AddSubgroup.mem_bot] at ht
    exact (log_pos (by norm_num : (1:ℝ) < 2)).ne' ht
  rintro ⟨a,⟨ha,ha'⟩,hl⟩
  exact (half_lt_self ha').not_ge (hl (a := a/2) ⟨hh a ha ha',half_pos ha'⟩)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {t b d : ℝ} {J : ℕ} {x : P.E}
  (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
include h hn hh

theorem extend (hx : x ≠ 0) (hs : ∀ t > (1:ℝ), ∃ c : ℝ, flow G t x = c • x)
    (he : Meet G d x 1 2) (ht : 0 < t) : Meet G d x 1 t := by
  have hd : Dense (Ratio.times h hn hh d x : Set ℝ) := by
    apply dense_half
    · change Meet G d x 1 (exp (log 2))
      rwa [exp_log (by norm_num)]
    intro a ha ha'
    apply root h hn hh hx hs (one_lt_exp_iff.mpr (half_pos ha'))
    rw [← exp_add,add_halves]
    exact ha
  unfold Meet
  refine ext_inner_right ℝ fun y => ?_
  have hc := isClosed_eq (Ratio.continuous_test G (G.orbit d x 1) y)
    (((step G 1).continuous.comp (Ratio.continuous_orbit G x d)).inner (𝕜 := ℝ)
      (continuous_const (y := y)))
  have hu := closure_minimal (s := (Ratio.times h hn hh d x : Set ℝ))
    (fun _ hz => congrArg (fun z => ⟪z,y⟫_ℝ) hz) hc (hd (log t))
  simpa only [Set.mem_ofPred_eq,comp_apply,exp_log ht] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end
