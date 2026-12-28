module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Net

/-! # Gaussian reports on a rotated mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open Rotation Critical NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (SpinGroup)

namespace Schedule

variable {ν : Grid.Law} {W : Grid.Window} {k L : ℕ} {R N M : ℝ} {H : Grid.Marks}
    (h : Schedule ν W k R N L)

include h

theorem net_control (hM : 1 ≤ M) (ω : Grid.Net.Public H) (i : Grid.Net.Index k M × Fin 2) :
    Posterior.Controlled ν (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) ((Grid.Net.table W ν H k R M ω).signal i) := by
  have hr : 4 ≤ R := by linarith only [h.control.length_ge h.radius]
  rw [← net_signal W ν h.kmin hr hM ω i]
  exact (net R ω i).controlled W h.control.free h.kmin hr (H.range ω.2.2 i.1).2

theorem net_compare (hM : 1 ≤ M) (he : 1010 * M ≤ Real.exp N)
    (hm : (Fintype.card (Grid.Net.Index k M × Fin 2) : ℝ) ≤ (L : ℝ))
    (x y : Point 2) (g u : SpinGroup 3) (ω : H.Ω) :
    Comparison ν (Grid.Net.table W ν H k R M (y,u,ω)).signal
      (Grid.Net.table W ν H k R M (x,g,ω)).signal L := by

  have hd : ((L ^ 18 : ℕ) : ℝ) ≤ 2 * N := by
    rw [Nat.cast_pow]
    linarith only [h.degree, h.control.large]
  exact h.compare hm (h.net_control hM _) (h.net_control hM _)
    (h.control.net_moments h.radius h.rotation hd W h.kmin h.window hM he x y g u ω)

open Posterior.Cluster

variable {I : Type} [Fintype I] {T : Grid.Table I}

theorem row (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ (L : ℝ))
    (hs : ∀ i, Posterior.Controlled ν (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) (T.signal i)) {f : (I × Fin 2 → ℝ) → ℝ}
    (hf : Square (ν.toMeasure.prod (Grid.noise I))
      (fun p => f (Grid.report T p.1 p.2)) (Real.exp ((L : ℝ) ^ 2)))
    (he : ∀ y, (∑ i, (y i) ^ 2) ≤ (L : ℝ) ^ 4 → |f y| ≤ Real.exp (-((L : ℝ) ^ 6))) :
    MeanAbs (ν.toMeasure.prod (Grid.noise I)) (fun p => f (Grid.report T p.1 p.2))
      (Real.exp (-((L : ℝ) ^ 2))) :=
  mean_abs h.size hm (Signal.rate_pos _) h.rate (le_max_of_le_left (by norm_num)) h.budget hs
    hf (fun p => he (Grid.report T p.1 p.2))

end Schedule

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
