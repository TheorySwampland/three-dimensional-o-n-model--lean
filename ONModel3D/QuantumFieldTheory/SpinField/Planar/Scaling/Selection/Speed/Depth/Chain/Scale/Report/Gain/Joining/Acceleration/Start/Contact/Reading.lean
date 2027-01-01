module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! Along a real table arc the point and template coefficients are analytic as bounded tables, uniformly in the number of inserted marks. -/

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

variable {x : ℝ → Table.Map F.Tone}

def read (b : End F) (η : Wide) (x : ℝ → Table.Map F.Tone) (t : ℝ) :
    Table.Map (Index d) :=
  (coefficient M b).sampled η (F.put o η.width (x t))

theorem read_analytic (b : End F) (η : Wide)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width) :
    AnalyticAt ℝ (read M b η x) 0 :=
  ((coefficient M b).analytic_sampled η).comp_of_eq
    ((Slot.put_analytic o η _).comp hx) (by rw [h₀,F.put_slice])

theorem read_form (b : End F) (η : Wide)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, read M b η x t i =
      (coefficient M b).form (value F.cost F.period_pos (F.put o η.width (x t)) η.width) i := by
  have h := hx.continuousAt.tendsto
  rw [h₀] at h
  exact h.eventually (Slot.sampled_entry η (coefficient M b) (coefficient_one M b))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
