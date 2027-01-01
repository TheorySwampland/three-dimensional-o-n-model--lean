module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Input

/-! The annular mass and the registered domain are uniform in the depth of the magnetic contact. -/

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

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

variable {p : Root} {y : Point 2}

theorem fair (h : Ample F T K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Carrier F u r X p.2.2) (hm : IsPoint p.2.2 p.2.1) (n : ℕ) :
    Fair volume (density F T) (fun _ => 1) K (p,n) := by
  have ht := h.halo hf hp (Passage.entry_clear hw hf hm) (root p).2.2 n
  have he := ht.mass (nonempty_word F T (p,n))
  exact he

theorem input (h : Ample F T K) (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (hy : ((p,n),y) ∈ domain F T) :
    Passage.SiteInput F T K u r X (word F T (p,n)) (location F T ((p,n),y)).2.2 :=
  Passage.halo_input h hs.fit hs.templates hs.small hw hm hy

def padRatio (F : Frame κ) (T : Tuning κ) (v : SiteAt) :=
  carry F false (location F T v) / price F false v.1.1.1 (word F T v.1)

theorem measurable_padRatio (F : Frame κ) (T : Tuning κ) : Measurable (padRatio F T) :=
  ((measurable_carry ..).comp (measurable_location F T)).div
    (price_meas F false ((measurable_fst.comp measurable_fst).comp measurable_fst)
      ((measurable_word ..).comp measurable_fst))

theorem padRatio_le (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (hy : ((p,n),y) ∈ domain F T) :
    |padRatio F T ((p,n),y)| ≤ Passage.anchorCost F T := by
  rw [padRatio,abs_of_pos (div_pos (carry_pos ..) (price_pos ..)),div_le_iff₀ (price_pos ..)]
  exact Passage.halo_price hs hw hm hy p.1

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
