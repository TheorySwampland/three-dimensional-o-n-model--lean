module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Measurable

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Variable coefficients at a random root -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}

variable {Ω : Type} [MeasurableSpace Ω] {D : Ω → Table I} {V : Ω → Weight I}

theorem measurable_chain_with (ν : Law) (h : MeasurablePlan M D)
    (hw : ∀ n i b, Measurable fun ω => V ω n i b)
    {y : Ω → I × Fin 2 → ℝ} (hy : ∀ u, Measurable fun ω => y ω u) (n : ℕ) :
    Measurable fun ω => chain ν M (V ω) (D ω) (y ω) n := by
  classical
  unfold chain
  refine measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => ?_))
  refine Measurable.ite (h.cutoff n i) ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun b _ => ?_
  exact (hw n i b).mul (Posterior.measurable_mixed_with ν (S := fun ω => (D ω).signal)
    (V := fun ω => (D ω).velocity) (y := y) h.signal h.velocity hy n i b)

theorem measurable_root_with (ν : Law) (h : MeasurablePlan M D)
    (hw : ∀ n i b, Measurable fun ω => V ω n i b) :
    Measurable fun p : Ω × SpinConfiguration 2 => root ν M (V p.1) (D p.1) p.2 := by
  let U := (Ω × SpinConfiguration 2) × (I × Fin 2 → ℝ)
  let g : U → Ω := fun p => p.1.1
  let y : U → I × Fin 2 → ℝ := fun p => Mesh.Grid.report (D (g p)) p.1.2 p.2
  have hy (u) : Measurable fun p => y p u :=
    ((h.signal u).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
  have hg : Measurable g := measurable_fst.comp measurable_fst
  have ht (n) := measurable_chain_with ν (h.comp hg) (V := V ∘ g)
    (fun k i b => (hw k i b).comp hg) hy n
  exact ((ht 2).add (ht 3)).stronglyMeasurable.integral_prod_right'
    (ν := noise I) |>.measurable

theorem measurable_centered_with (ν : Law) (h : MeasurablePlan M D)
    (hw : ∀ n i b, Measurable fun ω => V ω n i b) :
    Measurable fun p : Ω × SpinConfiguration 2 =>
      centered ν (root ν M (V p.1) (D p.1)) p.2 := by
  have hm := measurable_root_with ν h hw
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)
  exact hm.sub (hi.measurable.comp measurable_fst)

theorem measurable_strain (h : Regular ν r a B T) (M : ℝ) (w : Weight I) :
    Measurable (strain ν M w T) := by
  classical
  have hm (n) : Measurable fun y => chain ν M w T y n := by
    unfold chain
    refine measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => ?_))
    by_cases hi : Included T M n i
    · simp only [hi, ite_true]
      exact Finset.measurable_fun_sum _ fun b _ => measurable_const.mul
        (Posterior.measurable_mixed ν (fun k => (h.signal ν (Or.inl rfl) k).measurable)
          (fun j d u => (h.velocity j d u).measurable) n i b)
    · simp only [hi, ite_false]
      exact measurable_const
  exact (hm 2).add (hm 3)

theorem measurable_root (h : Regular ν r a B T) (M : ℝ) (w : Weight I) :
    Measurable (root ν M w T) := by
  have hm : Measurable fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) =>
      Mesh.Grid.report T p.1 p.2 :=
    Measurable.of_eval fun u =>
      (((h.signal ν (Or.inl rfl) u).measurable).comp measurable_fst).add
        ((measurable_pi_apply _).comp measurable_snd)
  exact (((measurable_strain h M w).comp hm).stronglyMeasurable.integral_prod_right'
    (ν := noise I)).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
