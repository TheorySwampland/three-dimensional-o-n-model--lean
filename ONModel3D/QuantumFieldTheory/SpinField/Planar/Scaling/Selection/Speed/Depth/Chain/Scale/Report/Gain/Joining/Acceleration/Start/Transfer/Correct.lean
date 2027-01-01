module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Recursion

/-! Correctness of the insertion at the current opening depth is quantified over the full exterior test. At the next step only the scalar side may switch its test. -/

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

open Passage (SiteOpen)

variable {D : Bool → Kernel} {d : Vector F} {A : Dual F} {W V : Values}
    {p : Place} {j : Bool} {a₀ : Wide} {z f : Table.Map Flow.Family}

def Scalar (F : Frame κ) (a₀ : Wide) (z : Table.Map Flow.Family) (c : ℝ) (W : Values) :=
  ∀ w, Proper F w → price F true a₀ w * z w = amount c w * W w

def Correct (F : Frame κ) (K u r : ℝ) (a₀ : Wide) (c : ℝ) (W : Values)
    (d : Vector F) (A : Dual F) (n : ℕ) (D : Bool → Kernel) :=
  ∀ (j : Bool) (p : Place) (X : Finset Site), SiteOpen F K u r X n p.2.1 p.2.2 →
    a₀.val ≤ p.1.val → ∀ (V : Values) (f : Table.Map Flow.Family),
    Reads F u r X j p.1 f c V →
      carry F j p * D j f p = amount c p.2.1 * openValue F W d A n V p.2.1 p.2.2

theorem start_correct (hs : Start.Contact.Setup F T u) (hc : 1 ≤ c)
    (hz : Scalar F a₀ z c W) (d : Vector F) (A : Dual F) :
    Correct F K u r a₀ c W d A 0 (opened F T K a₀ hc z d A 0) := by
  intro j p X h ha V f hf
  exact plain_value hs h.registered h.opens hf (extend_samples ha z hz) hc d

theorem Correct.bypass_value (ih : Correct F K u r a₀ c W d A n D)
    (h : SiteOpen F K u r X (n+1) p.2.1 p.2.2) (hb : p ∈ blocked F)
    (hf : Fit F) (ha : a₀.val ≤ p.1.val) (hv : Reads F u r X j p.1 f c V) :
    carry F j p * (c * bypass F j K (D j f) p) =
      amount c p.2.1 * openValue F W d A n V (dropped F p).2.1 p.2.2 := by
  have hp := carry_pos F j p
  have he := ih j (dropped F p) X (h.drop hf hb) ha V f hv
  have hm := dropped_marks h hf hb c
  refine (congrArg (fun x => carry F j p * (c*x)) (bypass_exact h hf hb j (D j f))).trans ?_
  rw [dropRatio]
  calc
    _ = c * (carry F j (dropped F p) * D j f (dropped F p)) := by field_simp
    _ = _ := by rw [he,← mul_assoc,hm]; rfl

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
