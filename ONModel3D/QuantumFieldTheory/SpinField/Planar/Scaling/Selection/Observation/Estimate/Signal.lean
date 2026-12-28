module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! The speed signal uses the three original centered lattice
differences at the same terminal free wall. The support radius for
the divergence is one site larger than the radius of the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Speed (spacing)
open Equator.Peak.Wall (terminal initial tendsto_terminal)

def signal (U : ℝ → Raw) (t : ℝ) : ℝ :=
  ∑ j, prediction (vector (spacing t) (U t) j) (terminal t)

theorem signal_nonneg (U : ℝ → Raw) (t : ℝ) : 0 ≤ signal U t :=
  Finset.sum_nonneg fun _ _ => prediction_nonneg _ _

theorem signal_eq (U : ℝ → Raw) (t : ℝ) :
    signal U t = Real.exp t ^ 4 *
      ∑ j, prediction (Displacement.divergence (U t) j) ⌊Real.exp t⌋₊ := by
  simp only [signal, vector, spacing, Real.exp_neg, inv_inv, prediction_smul,
    abs_of_nonneg (pow_pos (Real.exp_pos t) 4).le, terminal, Finset.mul_sum]

theorem bounded_vector {U : Raw} (h : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (a : Spacing) (j : Fin 3) : IsBoundedObservable (vector a U j) := by
  have hc (i : Fin 3) : IsBoundedObservable (Displacement.central i (fun σ => U σ i j)) :=
    (((h i j).translate (Displacement.step i)).sub
      ((h i j).translate (-Displacement.step i))).smul _
  have he : Displacement.divergence U j =
      fun σ => ∑ i, Displacement.central i (fun τ => U τ i j) σ := by
    funext σ
    rw [Displacement.divergence, Finset.sum_apply]
  rw [vector, he]
  exact (IsBoundedObservable.sum _ hc).smul _

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {h : ℕ → ℝ} {α δ A C K q : ℝ}

/-- Real inverse spacings are allowed. The integer radius enters only
in the support estimate and the terminal free wall. -/
theorem template (hν : IsFreeBoundaryState betaChi ν) {U : ℝ → Raw} {B : ℝ → ℝ}
    (hh : ReportScaleBound h α δ) (hC : 0 < C) (hA : 0 ≤ A)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hl : ∀ᶠ t in atTop,
      Construction.Mesh.Local ν (U t) (reportRadius h C A (terminal t)) (B t))
    (hb : ∀ᶠ t in atTop, ∀ i j, IsBoundedObservable (fun σ => U t σ i j)) :
    ∃ T : Equator.Peak.Wall.Template (signal U), T.A = 3 ∧
      ∀ t, ∃ i, T.X t = vector (spacing t) (U t) i := by
  refine Equator.Peak.Wall.component (fun t => vector (spacing t) (U t)) le_rfl
    (hb.mono fun t h' => bounded_vector h' (spacing t)) ?_ (Eventually.of_forall fun _ => le_rfl)
  intro ρ hρ
  filter_upwards [hl, tendsto_terminal.eventually (hh.radius_fits hC hA ht 2 hρ),
    tendsto_terminal.eventually ((hh.tendsto_radius hC hA ht).eventually_ge_atTop 1)]
    with t hl' hf hs i
  have hr : reportRadius h C A (terminal t) + 1 ≤ initial ρ t := by
    unfold initial
    omega
  exact (Displacement.InBox.enlarge (local_vector hν hl' (spacing t) i) hr).dependsOn

/-- The measured mesh at the integer wall also provides a template for
the entire real-time family. -/
theorem template_of_mesh (hν : IsFreeBoundaryState betaChi ν) {U : Construction.Mesh.Network}
    (hh : ReportScaleBound h α δ) (hC : 0 < C) (hA : 0 ≤ A)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hl : Construction.Mesh.LocalBound ν U h A C K q)
    (hb : ∀ᶠ n in atTop, ∀ i j,
      IsBoundedObservable (fun σ => Construction.Mesh.sample U h A n σ i j)) :
    let V := Construction.Mesh.sample U h A ∘ terminal
    ∃ T : Equator.Peak.Wall.Template (signal V), T.A = 3 ∧
      ∀ t, ∃ i, T.X t = vector (spacing t) (V t) i :=
  template hν (B := fun t => K * (Construction.Mesh.length h (terminal t))⁻¹ ^ 3 *
    Construction.Mesh.depth A (h (terminal t)) ^ q) hh hC hA ht
    (tendsto_terminal.eventually hl) (tendsto_terminal.eventually hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end
