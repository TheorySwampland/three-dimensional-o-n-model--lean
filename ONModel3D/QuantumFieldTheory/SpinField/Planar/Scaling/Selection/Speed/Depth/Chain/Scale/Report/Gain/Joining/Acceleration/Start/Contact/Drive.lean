module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Reading

/-! Read all contact coefficients on the given analytic arc, multiply by its velocity, and use the resulting common plan for the repriced frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {o : F.Tables} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  {d : ℕ} (M : Motor F T d o)

open Filter
open scoped Topology

variable {G : Frame κ} {c : ℝ} {θ : Wide} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c θ o g x y) (v : ℝ → Fin d → ℝ)

def drive (i : Key G d) (t : ℝ) :=
  v t i.2 • read M (move e.ends i.1) θ x t

theorem drive_analytic (hv : AnalyticAt ℝ v 0) (i : Key G d) :
    AnalyticAt ℝ (drive M e v i) 0 :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i.2).analyticAt _).comp
    hv).smul (read_analytic M _ θ e.first e.left)

theorem drive_plan (hv : AnalyticAt ℝ v 0) :
    ∃ K ≥ (1:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (Plan G (drive M e v) K t) :=
  plan (drive_analytic M e v hv)

theorem drive_form :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (i : Key G d) n a,
      drive M e v i t (n,a,i.2) = v t i.2 * (coefficient M (move e.ends i.1)).form
        (value F.cost F.period_pos (F.put o θ.width (x t)) θ.width) (n,a,i.2) := by
  filter_upwards [eventually_all.mpr fun i : Key G d =>
    read_form M (move e.ends i.1) θ e.first e.left] with t ht i n a
  rw [← ht i]
  rfl

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
