module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The raw score times a finite product of noisy outputs has a
second moment independent of the number of unmarked reports.
This permits clipping the entire product before changing priors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal)
open Equator.Trace.Source.Local.Report (mark mark_square markCost noise_eq noiseCost)
open Selection.Observation.Estimate.Ward
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {A : Finset Site} {L h a B : ℝ}
    {V : I → Chain.Label → Fin 2 → Observable} {n : ℕ}

def energy (a B c : ℝ) (n : ℕ) :=
  2 * (momentCost a B 8 + noiseCost 8) + 2 * markCost a B c n

private theorem two (x y z w m : ℝ) :
    ((x*y+z*w)*m)^2 ≤ (|x|^8+|y|^8) + (|z|^8+|w|^8) + 2*(m^2)^2 := by
  simp only [Even.pow_abs (by decide : Even 8)]
  linarith only [sq_nonneg (x*y*m-z*w*m),sq_nonneg (x^2*y^2-m^2),
    sq_nonneg (z^2*w^2-m^2),sq_nonneg (x^4-y^4),sq_nonneg (z^4-w^4),
    sq_nonneg (x^2*y^2),sq_nonneg (z^2*w^2)]

theorem raw_square (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hv : ∀ i b j, Controlled ν a B (V i b j))
    (i : I) (b : Chain.Label) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    Cluster.Square (ν.toMeasure.prod (Grid.noise I))
      (fun p => rawScore T.signal V i b p * mark T e c p) (energy a B c n) := by
  let μ := ν.toMeasure.prod (Grid.noise I)
  let F (j : Fin 2) (p : Sample I) := |V i b j p.1|^8 + |p.2 (i,j)|^8
  have hF (j) : Integrable (F j) μ ∧ (∫ p, F j p ∂μ) ≤ momentCost a B 8 + noiseCost 8 := by
    obtain ⟨hs,he⟩ := (hv i b j).abs_moment ha hB 8
    have hn : Integrable (fun ξ : I × Fin 2 → ℝ => |ξ (i,j)|^8) (Grid.noise I) :=
      (Chain.Detector.noise_window (i,j)).moment 8
    refine ⟨(hs.comp_fst _).add (hn.comp_snd _),?_⟩
    unfold F μ
    rw [integral_add (hs.comp_fst (Grid.noise I)) (hn.comp_snd ν.toMeasure),
      integral_fun_fst (fun σ => |V i b j σ|^8),
      integral_fun_snd (fun ξ : I × Fin 2 → ℝ => |ξ (i,j)|^8),
      probReal_univ,probReal_univ,one_smul,one_smul,noise_eq]
    exact add_le_add he le_rfl
  have hm : Measurable (fun p => rawScore T.signal V i b p * mark T e c p) :=
    ((measurable_raw_test (fun u => (ht.signal u).measurable)
      (fun i b j => (hv i b j).measurable) i b).comp
      (measurable_fst.prodMk (measurable_output (fun u => (ht.signal u).measurable)))).mul
      (Equator.Trace.Source.Local.Report.measurable_mark ht e c)
  have hz := mark_square ht ha hB e c
  have hi : Integrable (fun p => (mark T e c p ^ 2)^2) μ := hz.integrable
  have hh := ((hF 0).1.add (hF 1).1).add (hi.const_mul 2)
  have he (p : Sample I) : (rawScore T.signal V i b p * mark T e c p)^2 ≤
      (F 0 p + F 1 p) + 2*(mark T e c p ^ 2)^2 := by
    rw [rawScore_eq,Fin.sum_univ_two]
    exact two ..
  have hu := hh.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall he)
  refine ⟨hm,hu,(integral_mono hu hh he).trans ?_⟩
  rw [integral_add' ((hF 0).1.add (hF 1).1) (hi.const_mul 2),
    integral_add' (hF 0).1 (hF 1).1,integral_const_mul]
  have hm' : (∫ p, (mark T e c p ^ 2)^2 ∂μ) ≤ markCost a B c n := hz.le
  unfold energy
  linarith only [(hF 0).2,(hF 1).2,hm']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
