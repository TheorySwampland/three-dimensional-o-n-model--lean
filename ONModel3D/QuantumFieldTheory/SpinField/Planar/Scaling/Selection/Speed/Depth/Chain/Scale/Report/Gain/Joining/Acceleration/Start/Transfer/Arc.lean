module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Law

/-! Taylor expansion of the shell operator can be taken at every sufficiently small center. Each coefficient acts on the original support and respects the original price comparison. -/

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

open scoped NNReal

variable {B : ℝ → Operator} {a₀ : Wide} {s : ℝ≥0} {t : ℝ}

abbrev Expansion (B : ℝ → Operator) (K : ℝ) (s : ℝ≥0) (t : ℝ) :=
  Series (fun _ _ => True) B K s t

theorem arc (ha : AnalyticAt ℝ B 0) (h : ∀ t, Law F u r a₀ (B t)) :
    ∃ K ≥ (1:ℝ), ∃ s > (0:ℝ≥0), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖t‖ < (s:ℝ) ∧ Nonempty (Expansion B K s t) := by
  apply center B ha (fun t => (h t).normal)
  intro t x f hf
  have he : f = 0 := Table.ext fun y => hf y trivial
  rw [he,map_zero]
  rfl

theorem law_coeff (e : Expansion B K s t) (hs : 0 < s)
    (h : ∀ x, Law F u r a₀ (B x)) (n : ℕ) : Law F u r a₀ (e.z n) := by
  refine ⟨e.normal n,?_⟩
  intro w X m hw hm a b ha hb f g he
  exact e.match_value hs (a,m,w) (b,m,w) f g (Slot.price F a.val w) (Slot.price F b.val w)
    (fun x => (h x).agree hw hm ha hb f g he) n

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
