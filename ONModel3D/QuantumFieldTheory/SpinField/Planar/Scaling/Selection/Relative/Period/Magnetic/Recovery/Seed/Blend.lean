module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Multiply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Vector
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Pass finite graph expansions through multilinear placement using a real basis of the full jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

def blend [Fintype I] (c : I → Jet ℂ n) (x : I → X) : Values n X :=
  fun l => ∑ i, component l (c i) • x i

theorem blend_basis (x : Values n X) : blend (basis n) x = x := by
  funext l
  simp only [blend,component,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply,ite_smul,zero_smul,one_smul,sum_ite_eq',mem_univ,ite_true]

theorem blend_vector [Fintype I] (c : I → Jet ℂ n) (x : I → Values n X) :
    vector c x =
      blend (fun ij : I × Index n => c ij.1 * basis n ij.2) (fun ij => x ij.1 ij.2) := by
  funext l
  rw [vector,blend,Fintype.sum_prod_type]

theorem blend_pair [Fintype I] (c : I → Jet ℂ n) (x : I → X)
    (f : Values n (X →L[ℝ] ℝ)) :
    pair f (blend c x) = ∑ i, c i * ∑ j, f j (x i) • basis n j := by
  have he (T : X →L[ℝ] ℝ) : Recovery.evaluate (blend c x) T = ∑ i, T (x i) • c i := by
    simp only [Recovery.evaluate,blend,map_sum,map_smul,smul_eq_mul,sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rhs; rw [← assemble (c i)]
    rw [Finset.smul_sum]
    exact sum_congr rfl fun l _ => by rw [smul_smul,mul_comm]
  simp only [pair,he,mul_sum,mul_smul_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]

theorem assemble_product (c : Fin k → Jet ℂ n) (l : Index n) :
    (∑ σ : Fin k → Index n, component l (Local.factor σ) *
      ∏ i, component (σ i) (c i)) = component l (∏ i, c i) := by
  have he : (∏ i, c i) = ∏ i, ∑ j, component j (c i) • basis n j :=
    prod_congr rfl fun i _ => (assemble _).symm
  rw [he,Fintype.prod_sum,map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem multiply_blend {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (c : ∀ i, ι i → Jet ℂ n) (x : ∀ i, ι i → X) :
    Local.multiply n f (fun i => blend (c i) (x i)) =
      blend (fun t : ∀ i, ι i => ∏ i, c i (t i)) (fun t => f (fun i => x i (t i))) := by
  funext l
  simp only [Local.multiply,blend,ContinuousMultilinearMap.map_sum,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have he (σ : Fin k → Index n) := f.map_smul_univ
    (fun i => component (σ i) (c i (t i))) (fun i => x i (t i))
  simp only [he,smul_smul]
  rw [← Finset.sum_smul,assemble_product (fun i => c i (t i))]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
