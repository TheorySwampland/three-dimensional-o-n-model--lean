module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Displacement

/-! The unchanged coefficients of the restricted bulk row sum at every point in the translated interval. -/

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

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)


variable {b : ℝ} {y : Space}

open scoped NNReal

variable {x : ℝ → Kernel} {s : ℝ≥0} {t : ℝ} {θ a₀ : Wide}
    {E : Set (Flow.Family × Space)}
    (hb : Size F u r b) (hE : MeasurableSet E) (e : Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b a₀ (x y))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

theorem translate (z : ℝ) (hz : ‖z‖ < (s:ℝ)) (ha : a₀.val ≤ a.val) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun n : ℕ => z^n * N.eval _ ((bare hb hE e hs h hw hK X).run a n w) f)
      (∫ y in region r X, weight F T b a E w.val y * placed (x (t+z)) F T b a f w.val y) := by
  have he := reverse hb hE (e.displace z) hs (fun p => h (t+z+p)) hw hK
    (by rwa [norm_neg]) ha w f
  rw [neg_neg,add_zero] at he
  exact he

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
