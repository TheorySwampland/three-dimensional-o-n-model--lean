module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Balance

/-! Specialize the normal halo operator to the true velocity, dual matrix, refinement factors, and contact shell factors. All are read on one and the same real arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (s : F.Solvable ι T d o W)

variable (hK : 0 ≤ K) (hc : 1 ≤ c) (v : ℝ → Fin d → ℝ)

def localKernel (K : ℝ) (t : ℝ) : Kernel :=
  action G T K a₀ hc (sample G g a₀ y t) (column e s v t) (matrix e s t)
    (sampled (shrink s) a₀ x t)

def shellKernel (t : ℝ) : Shell.Operator :=
  Shell.halo G T hK c (sampled (shell s) a₀ x t) (localKernel e s hc v K t)

omit [Nonempty κ] in
theorem local_analytic (K : ℝ) (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (localKernel e s hc v K) 0 :=
  action_analytic G T K a₀ hc (sample_analytic e) (column_analytic e s hv)
    (matrix_analytic e s) (sampled_analytic e (shrink s))

theorem shell_analytic (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (shellKernel e s hK hc v) 0 :=
  Shell.analytic G T hK c (sampled_analytic e (shell s)) (local_analytic e s hc v K hv)

theorem shell_law (h : Ample G T K) (hs : Start.Contact.Setup G T u) (t : ℝ) :
    Shell.Law G u r a₀ (shellKernel e s hK hc v t) :=
  Shell.law h hs hK hc a₀ _ _ _ _ _

open scoped NNReal

theorem shell_series (h : Ample G T K) (hs : Start.Contact.Setup G T u)
    (hv : AnalyticAt ℝ v 0) :
    ∃ M ≥ (1:ℝ), ∃ R > (0:ℝ≥0), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖t‖ < (R:ℝ) ∧ Nonempty (Shell.Expansion (shellKernel e s hK hc v) M R t) :=
  Shell.arc (shell_analytic e s hK hc v hv)
    (shell_law (r := 1) e s hK hc v h hs)

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
