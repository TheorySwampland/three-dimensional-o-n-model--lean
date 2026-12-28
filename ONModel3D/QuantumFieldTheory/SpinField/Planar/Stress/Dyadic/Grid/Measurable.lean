module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Continuous

/-! # Measurability of the noise-averaged strain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {ν : Law}
    {M : ℝ} {D : Ω → Table I}

/-- Public parameters are fixed when differentiating the Gaussian score. -/
structure MeasurablePlan (M : ℝ) (D : Ω → Table I) : Prop where
  pos : ∀ i, Measurable fun ω => (D ω).pos i
  cutoff : ∀ n (i : Fin n → I), MeasurableSet {ω | Included (D ω) M n i}
  signal : ∀ u, Measurable fun p : Ω × SpinConfiguration 2 => (D p.1).signal u p.2
  velocity : ∀ i b j, Measurable fun p : Ω × SpinConfiguration 2 =>
    (D p.1).velocity i b j p.2

omit [Fintype I] in
theorem MeasurablePlan.comp {Ω' : Type} [MeasurableSpace Ω'] {g : Ω' → Ω}
    (h : MeasurablePlan M D) (hg : Measurable g) :
    MeasurablePlan M (D ∘ g) where
  pos i := (h.pos i).comp hg
  cutoff n i := (h.cutoff n i).preimage hg
  signal u := (h.signal u).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  velocity i b j := (h.velocity i b j).comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem MeasurablePlan.chain (h : MeasurablePlan M D)
    {y : Ω → I × Fin 2 → ℝ} (hy : ∀ u, Measurable fun ω => y ω u)
    (ν : Law) (c : Part) (n : ℕ) :
    Measurable fun ω => Grid.chain ν M c (D ω) (y ω) n := by
  classical
  unfold Grid.chain
  refine measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => ?_))
  refine Measurable.ite (h.cutoff n i) ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun b _ => ?_
  have hp : Measurable fun ω => (D ω).pos ∘ i :=
    Measurable.of_eval fun j => h.pos (i j)
  exact ((Chain.continuous_weight n (polarization c) b).measurable.comp hp).mul
    (Posterior.measurable_mixed_with ν (S := fun ω => (D ω).signal)
      (V := fun ω => (D ω).velocity) (y := y) h.signal h.velocity hy n i b)

theorem MeasurablePlan.root (h : MeasurablePlan M D) (ν : Law) (c : Part) :
    Measurable fun p : Ω × SpinConfiguration 2 => Grid.root ν M c (D p.1) p.2 := by
  let U := (Ω × SpinConfiguration 2) × (I × Fin 2 → ℝ)
  let g : U → Ω := fun p => p.1.1
  let y : U → I × Fin 2 → ℝ := fun p => report (D (g p)) p.1.2 p.2
  have hy (u) : Measurable fun p => y p u :=
    ((h.signal u).comp measurable_fst).add ((measurable_pi_apply u).comp measurable_snd)
  have hd : MeasurablePlan M (D ∘ g) := h.comp (measurable_fst.comp measurable_fst)
  have hf := (hd.chain hy ν c 2).add (hd.chain hy ν c 3)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := noise I)).measurable

theorem MeasurablePlan.centered (h : MeasurablePlan M D) (ν : Law) (c : Part) :
    Measurable fun p : Ω × SpinConfiguration 2 =>
      Grid.centered ν (Grid.root ν M c (D p.1)) p.2 := by
  have hm := h.root ν c
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)
  exact hm.sub (hi.measurable.comp measurable_fst)

theorem Regular.measurable_strain {r : ℕ} {a B : ℝ} {T : Table I}
    (h : Regular ν r a B T) (M : ℝ) (c : Part) : Measurable (strain ν M c T) := by
  classical
  have hm (n) : Measurable fun y => chain ν M c T y n := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
