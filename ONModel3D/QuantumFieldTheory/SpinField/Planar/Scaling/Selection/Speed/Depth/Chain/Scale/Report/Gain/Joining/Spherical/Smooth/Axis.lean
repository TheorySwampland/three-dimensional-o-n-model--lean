module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Move
public import NonzeroQFT.RegularitySuffixBasis
import Mathlib.Tactic.Ring

/-! Turn a chosen separating coordinate into positive time. Displacing a suffix becomes a single time translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply shiftProbe shiftProbe_apply)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift)

private def matrix (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => if Equiv.swap 0 i j = k then 1 else 0

private theorem orthogonal (i : Fin 3) : (matrix i).transpose * matrix i = 1 := by
  apply mul_eq_one_comm.mp
  ext j k
  simp only [Matrix.mul_apply,Matrix.transpose_apply,matrix,Matrix.of_apply,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,Equiv.apply_eq_iff_eq,Matrix.one_apply]
  by_cases h : j = k
  · simp [h]
  simp [h,Ne.symm h]

def turn (i : Fin 3) (b : ℝ) (x : Point 2) : Point 2 :=
  (fun k => x (Equiv.swap 0 i k)) + time (-b)

theorem turn_at (i : Fin 3) (b : ℝ) (x : Point 2) : turn i b x 0 = x i - b := by
  rw [turn,Pi.add_apply,time_at,Equiv.swap_apply_left,sub_eq_add_neg]

theorem turn_continuous (i : Fin 3) (b : ℝ) : Continuous (turn i b) :=
  (continuous_pi fun k => continuous_apply (Equiv.swap 0 i k)).add continuous_const

theorem turn_injective (i : Fin 3) (b : ℝ) : Function.Injective (turn i b) := by
  intro x y h
  have he := add_right_cancel h
  funext k
  obtain ⟨l,rfl⟩ := (Equiv.swap 0 i).surjective k
  exact congrFun he l

variable {n : ℕ} {e : Equiv.Perm (Fin n)} {i : Fin 3} {k : Fin n}
    {j : Fin n} (t : ℝ) (x : Config 2 n)

theorem turn_read (hk : Conformal K Δ) (c : Fin n → Fin 2) (hx : Function.Injective x)
    (i : Fin 3) (b : ℝ) : K n c (turn i b ∘ x) = K n c x := by
  have he (z : Point 2) : (matrix i).mulVec z = (fun k => z (Equiv.swap 0 i k)) := by
    funext k
    simp [matrix,Matrix.mulVec,dotProduct,ite_mul]
  simpa only [he,turn,Function.comp_def] using rigid hk (matrix i) (orthogonal i) (time (-b)) c hx

theorem turn_low (hj : ¬ k ≤ e j) (b : ℝ) :
    turn i b (configurationSuffixShift e i k.val t x j) = turn i b (x j) := by
  have hh : ¬ k.val ≤ (e j).val := hj
  simp [turn,configurationSuffixShift,hh]

theorem turn_high (hj : k ≤ e j) (b δ : ℝ) :
    turn i b (configurationSuffixShift e i k.val t x j) =
      turn i (b+δ) (x j) + time (δ+t) := by
  have hh : k.val ≤ (e j).val := hj
  funext l
  by_cases hl : l = 0
  · subst l
    rw [turn_at,Pi.add_apply,turn_at,time_at,configurationSuffixShift,ite_eq_left ⟨rfl,hh⟩]
    ring
  have he : Equiv.swap 0 i l ≠ i :=
    fun h => hl ((Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm))
  simp [turn,configurationSuffixShift,time,he,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
