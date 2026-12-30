module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Sample
import Mathlib.Tactic.Positivity

/-! Change the temporary pin by subtracting the response to the
forcing and inverting the finite detector. The forcing is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Finset Real Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving delay_summable)
open scoped Topology
open scoped Ring

variable {X E σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter σ} {K : σ → ℕ} {γ c C δ L : ℝ}
    {V : σ → ℤ → ℕ → E →L[ℝ] E} {U : ℕ → E →L[ℝ] E}
    {J : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}
    (d : Window l K V X)
    {n : ℕ}

def change (A : X →L[ℝ] X) (B : Source X E n →L[ℝ] X) : Source X E n →L[ℝ] Source X E n :=
  (A.comp (ContinuousLinearMap.fst ℝ X _ -
    B.comp ((ContinuousLinearMap.inr ℝ X _).comp (ContinuousLinearMap.snd ℝ X _)))).prod
      (ContinuousLinearMap.snd ℝ X _)

variable {A : X →L[ℝ] X} {B : Source X E n →L[ℝ] X}

theorem change_apply (f : Source X E n) :
    change A B f = (A (f.1 - B (0,f.2)),f.2) := rfl

theorem change_pure (x : X) : change A B (x,0) = (A x,0) := by
  have hz : B (0,0) = 0 := map_zero B
  simp only [change_apply,hz,sub_zero]

theorem change_read (h : ∀ x, B (A x,0) = x) (f : Source X E n) :
    B (change A B f) = f.1 := by
  let g := f.1 - B (0,f.2)
  have he : change A B f = (A g,0) + (0,f.2) := by
    rw [change_apply,Prod.mk_add_mk,add_zero,zero_add]
  rw [he,map_add,h]
  exact sub_add_cancel _ _

theorem change_bound {M P : ℝ} (hA : ‖A‖ ≤ M) (hP : 0 ≤ P)
    (hB : ∀ f, ‖B f‖ ≤ P * ‖tilt X E (interval n) (-γ) f‖) (f : Source X E n) :
    ‖tilt X E (interval n) (-γ) (change A B f)‖ ≤
      (M*(1+P)+1) * ‖tilt X E (interval n) (-γ) f‖ := by
  let Z := tilt X E (interval n) (-γ) f
  have hm := (norm_nonneg _).trans hA
  have hx : ‖f.1‖ ≤ ‖Z‖ := by rw [Prod.norm_def Z]; exact le_max_left _ _
  have hy : ‖Z.2‖ ≤ ‖Z‖ := by rw [Prod.norm_def Z]; exact le_max_right _ _
  have hz : ‖tilt X E (interval n) (-γ) (0,f.2)‖ ≤ ‖Z‖ := by
    rw [Prod.norm_def]
    exact max_le (show ‖(0:X)‖ ≤ ‖Z‖ by simp) hy
  rw [Prod.norm_def,add_mul,one_mul]
  refine max_le ?_ (hy.trans (le_add_of_nonneg_left (by positivity)))
  change ‖A (f.1 - B (0,f.2))‖ ≤ _
  refine le_add_of_le_of_nonneg ((A.le_of_opNorm_le hA _).trans ?_) (norm_nonneg _)
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hx
    ((hB _).trans (mul_le_mul_of_nonneg_left hz hP)))) hm

theorem Window.solve_limit {a : σ → X} {x : X} (h : Tendsto a l (𝓝 x)) (j : ℤ) :
    Tendsto (fun s => d.solve s j (a s,0)) l (𝓝 (d.pin x)) := by
  obtain ⟨γ,hγ,hγ'⟩ := exists_between d.positive
  obtain ⟨B,_,hb⟩ := d.bound γ ⟨hγ,hγ'⟩
  have he := ((tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul B).mul_const (discount γ j)
  rw [mul_zero,zero_mul] at he
  have hu : Tendsto (fun s => d.solve s j (a s-x,0)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hb] with s hs
    rw [← tilt_pure E (a s-x) (-γ) (K s)]
    exact (hs _).1 j
  have hv := hu.add (d.limit x j)
  rw [zero_add] at hv
  refine hv.congr fun s => ?_
  rw [← map_add,Prod.mk_add_mk,sub_add_cancel,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
