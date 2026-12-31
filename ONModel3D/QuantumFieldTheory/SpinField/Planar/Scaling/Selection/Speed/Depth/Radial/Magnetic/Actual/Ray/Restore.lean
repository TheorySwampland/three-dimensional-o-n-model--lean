module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Sampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore multilinear coefficients of the finite predictor from a
single list of directions per degree. The panel and the choices of
directions are independent of the comparison law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray

open Filter Finset Reference Meet.Reading Meet.Weight
open Word.Arm (Sampling)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k s a : ℕ} {B : ℝ}
    (u : Sampling X k) (F : X → Reverse.Row A s)

def restore : Coeff X (Test.Dual A) k :=
  ∑ i, (u.restore (Pi.single i 1)).smulRight (Reverse.extend (F (u.point i)))

theorem restore_apply (v : Fin k → X) (f : Test.Space A) :
    restore u F v f = u.restore (fun i => F (u.point i) (Reverse.crop s f)) v := by
  let z := fun i => F (u.point i) (Reverse.crop s f)
  have hz : ∑ i, z i • (Pi.single i 1 : Fin u.n → ℝ) = z := by
    simp_rw [← Pi.single_smul,smul_eq_mul,mul_one]
    exact univ_sum_single z
  change _ = u.restore z v
  conv_rhs => rw [← hz,map_sum]
  simp only [restore,_root_.sum_apply,map_smul,ContinuousMultilinearMap.smulRight_apply,
    _root_.smul_apply,smul_eq_mul,Reverse.extend_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem restore_diagonal
    (h : ∀ f, ∃ p : Coeff X ℝ k, ∀ x, p (fun _ => x) = F x f)
    (x : X) : restore u F (fun _ => x) = Reverse.extend (F x) := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨p,hp⟩ := h (Reverse.crop s f)
  simp only [restore_apply,Reverse.extend_apply,← hp,u.diagonal]

theorem restore_unit (h : ∀ x, ‖x‖ ≤ 1 → F x 1 = 0) (v : Fin k → X) :
    restore u F v (Test.tests A).one = 0 := by
  rw [restore_apply,Reverse.crop_one]
  have hz : (fun i => F (u.point i) 1) = 0 := funext fun i => h _ (u.small i)
  rw [hz,map_zero,_root_.zero_apply]

theorem restore_bound (hB : 0 ≤ B)
    (h : ∀ x, ‖x‖ ≤ 1 → Test.Spatial (Reverse.extend (F x)) a B)
    (v : Fin k → X) :
    Test.Spatial (restore u F v) a (‖u.restore‖ * B * ∏ i, ‖v i‖) := by
  refine Test.Spatial.of_unit (by positivity) fun n f hf => ?_
  rw [restore_apply,← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hb : ‖fun i => F (u.point i) (Reverse.crop s ((Test.tests A).expand (cubes.box n) f))‖ ≤
      B*(1+n)^a := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hf' : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => by
      rw [Real.norm_eq_abs]; exact hf x
    have he := (Test.block (Reverse.extend (F (u.point i))) n).le_opNorm_of_le hf'
    rw [Test.block_apply,mul_one] at he
    exact he.trans (h _ (u.small i) n)
  exact (mul_le_mul_of_nonneg_right (u.restore.le_opNorm_of_le hb)
    (by positivity : 0 ≤ ∏ i, ‖v i‖)).trans_eq (by ring)

theorem restore_limit {l : Filter ℕ} {S : ℕ → ℕ} {G : ∀ j, X → Reverse.Row A (S j)}
    (h : ∀ x, ‖x‖ ≤ 1 → ∀ f : Test.Space A,
      ∃ c : ℝ, Tendsto (fun j => Reverse.extend (G j x) f) l (𝓝 c))
    (v : Fin k → X) (f : Test.Space A) :
    ∃ c : ℝ, Tendsto (fun j => restore u (G j) v f) l (𝓝 c) := by
  choose c hc using fun i => h (u.point i) (u.small i) f
  refine ⟨∑ i, u.restore (Pi.single i 1) v * c i,?_⟩
  simp only [restore,_root_.sum_apply,ContinuousMultilinearMap.smulRight_apply,
    _root_.smul_apply,smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => (hc i).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray
end
