module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unitarity bounds at arbitrary integral and half-integral spin
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

variable {m : ℕ}

theorem Radial.spinor_bound (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary d x) (hx : x ≠ 0) (hs : A.Spin 1 x) : 1 ≤ d := by
  refine hb.coupling_bound (v := fun i => A.T i x) h (hp.axis h)
    (fun i => by rw [h.coupling_axis,one_smul]) ?_
  by_contra! hu
  unfold Spin casimir at hs
  simp only [hu,map_zero,Finset.sum_const_zero,neg_zero] at hs
  exact smul_ne_zero (by norm_num : ((↑(1 : ℕ) : ℝ) / 2) * (((1 : ℕ) : ℝ)/2 + 1) ≠ 0)
    hx hs.symm

theorem Radial.spin_bound (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary d x) (hx : x ≠ 0) (hs : A.Spin m x) (hm : 2 ≤ m) :
    (m : ℝ)/2 + 1 ≤ d := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨k,hk⟩ := column_nonzero hs hx (by linarith)
  exact hb.coupling_bound h (hp.column h _ k) (h.coupling_eigen hs k) hk

theorem Radial.spin_ceiling (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary d x) (hx : x ≠ 0) (hs : A.Spin m x) (hd : d ≤ 3) :
    m ≤ 4 := by
  by_contra! hm
  have hu := hb.spin_bound h hp hx hs (by omega)
  have hm' : (4 : ℝ) < m := by exact_mod_cast hm
  linarith

theorem Radial.spin_conserved (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary ((m : ℝ)/2+1) x) (hs : A.Spin m x) (k : Fin 3) :
    A.divergence (A.column ((m : ℝ)/2) x k) = 0 :=
  hb.divergence_zero h (hp.column h _ k) (h.coupling_eigen hs k)


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
