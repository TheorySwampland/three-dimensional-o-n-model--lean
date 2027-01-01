module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Pointer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Response

/-! Pull a single-point correction back to its position in the capped exterior. The mark remains the only newly registered location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

namespace Tip

open Transfer (Reads evaluate evaluate_eq)

theorem correction_law (hs : Start.Contact.Setup F T u) (i : Start.Contact.End F)
    (hc : 1 ≤ c) {d : ℕ} (j : Fin d) (z : Table.Map (Start.Contact.Index d)) :
    Transfer.Shell.Law F u r a₀ (correction T i c j z) := by
  refine ⟨correction_normal T i c j z,?_⟩
  intro w X m hw hm a b ha hb f g he
  have hf : Reads F u r X false a f c (evaluate F false a c f) :=
    fun w _ => evaluate_eq F false a hc f w
  have hg : Reads F u r X false b g c (evaluate F false a c f) :=
    fun w hw => (he w hw).symm.trans (evaluate_eq F false a hc f w)
  exact (correction_value (p := (a,m,w)) hs hw hm i hc j z hf).trans
    (correction_value (p := (b,m,w)) hs hw hm i hc j z hg).symm

def placed (b : Pair F) (l : Leg F b) (B : Operator) : Operator :=
  (N.pre (location b l) (measurable_location b l)).comp B

theorem placed_normal (b : Pair F) (l : Leg F b) {B : Operator} (h : Transfer.Normal B) :
    Transfer.Normal (placed b l B) :=
  (Transfer.normal_pre (measurable_location b l)).comp h

theorem placed_analytic (b : Pair F) (l : Leg F b) {B : ℝ → Operator} (h : AnalyticAt ℝ B 0) :
    AnalyticAt ℝ (fun t => placed b l (B t)) 0 :=
  Transfer.analytic_comp analyticAt_const h

theorem placed_value (b : Pair F) (l : Leg F b) (B : Operator) (f : Table.Map Flow.Family)
    (p : Root) : placed b l B f p = B f (location b l p) :=
  N.pre_apply (location b l) (measurable_location b l) (B f) p

theorem placed_law (hs : Start.Contact.Setup F T u) (b : Pair F) (l : Leg F b)
    {B : Operator} (h : Transfer.Shell.Law F u r a₀ B) :
    Exterior F u r a₀ b (placed b l B) := by
  intro w X m hw hm a a' ha ha' f g he
  rw [placed_value,placed_value]
  have hh := (support (p := (a,m,w)) hs.fit hw hm hs.templates b).2
  exact h.agree hh (point b l (a,m,w)) ha ha' f g he

end Tip

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
