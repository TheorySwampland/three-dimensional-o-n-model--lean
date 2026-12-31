module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Diagonal.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Definition
import Mathlib.Tactic.FinCases

/-! The diagonal kernel of the limiting table is positive on the entire line. Only the free state and scalar localization are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Diagonal

open Filter MeasureTheory
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open QFTInfra.LatticeMaximalCorrelation (Normal diagonalReflection)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open scoped Topology Classical

variable {k : Fin 3} {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {X : ℕ → Observable} {ι : Type} [Fintype ι]

theorem pair_limit (hk : k ≠ 2) (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hx : Scalar u t X) (A : Table u ν t X) (x y : ℝ) :
    Tendsto (fun j => ∫ σ,
      X j (moveSpin ((plane hk).mirror 0 (sites t j (line k y))) σ) *
        X j (moveSpin (sites t j (line k x)) σ) ∂ν.toMeasure) u
      (𝓝 (A.H 2 ![none,none] ![0,Pi.single 2 (1-(x-y)) + Pi.single k (1+(x-y))])) := by
  let z : Config 2 2 := ![reflected k y,line k x]
  let w (j : ℕ) : Fin 2 → Site :=
    ![(plane hk).mirror 0 (sites t j (line k y)),sites t j (line k x)]
  have hz : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z,separated hk x y,(separated hk x y).symm]
  have hw : Tendsto (fun j => Stress.position (mesh (terminal (t j))) ∘ w j) u (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · refine (((cube_continuous (Equiv.swap 2 k) (sign k)).tendsto _).comp (placed ht (line k y))).congr
        fun j => ?_
      simp only [Function.comp_apply,w,mirror_lattice]
      exact (lattice_at (Equiv.swap 2 k) (sign k) _ _).symm
    exact placed ht (line k x)
  have he : (fun i => -reflected k y + z i) =
      (![0,Pi.single 2 (1-(x-y)) + Pi.single k (1+(x-y))] : Config 2 2) := by
    funext i
    fin_cases i
    · exact neg_add_cancel _
    exact (neg_add_eq_sub _ _).trans (displacement hk x y)
  rw [← he,A.translate ht hν hx _ hz]
  refine ((A.read _).moving (x := w) hz hw).congr fun j => ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Fin.prod_univ_two,slots,slot,w,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem positive (hk : k ≠ 2) (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hx : Scalar u t X) (A : Table u ν t X) :
    Angle.LocalPositive (fun x =>
      (A.H 2 ![none,none] ![0,Pi.single 2 (1-x) + Pi.single k (1+x)] : ℂ)) := by
  refine ⟨1,one_pos,?_⟩
  intro ι _ c x _
  simp only [Complex.ofReal_re]
  have hl := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      (pair_limit hk hν ht hx A (x i) (x j)).const_mul (c i*c j)
  refine ge_of_tendsto hl ?_
  obtain ⟨_,_,hb⟩ := hx.price
  filter_upwards [hb (1/8) (by norm_num),hx.symmetry,
    eventually_all.mpr (fun i => height hk ht (x i))] with j hj hs hh
  exact pair_positive hk hν hj.1 hj.2.1 hs c (fun i => sites t j (line k (x i))) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Diagonal
end
