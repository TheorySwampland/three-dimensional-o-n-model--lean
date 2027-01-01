module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Expand


/-! The ordinary physical identity holds on the full finite span with a single joint expansion at all sites. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

open Echo (raised Atom)
open Chamber (site)
open Initial.Place (compose)
open Flow.Slot (scale)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Current.Multiple (norm_le_radius)

variable {A : Type} {I : Finset Site} {i : Site}
    (B₀ : Chamber F u I i) (hqu : q ≤ u)
    (x : Fin I.card → Flow.Slot.Local F q)
    (Y : Fin I.card → Values n (Mass F u))

variable {b : ℝ} (h : Seed.Aperture F q v u s b a) (hs : s ≤ 1)
    (w : Letter.Pattern A) (L : Dual ℝ (Jet ℂ n))
    (V : Values n (Mass F q)) (hV : Recognizes P₀ D V)
    {P₂ : Probes (n+1) F u} (p₂ : Full.Chart η P₂ H)

local notation "J" => Echo.Joint F q u n
local notation "G" => chamber F h.margin.positive_outer (Sigma.fst w) 0
local notation "h₁" => h.margin.inner.trans (h.margin.outer.trans hu)
local notation "h₂" => le_of_lt (h.margin.inner.trans h.margin.outer)

variable (x : Fin w.1.card → Flow.Slot.Local F q)
    (Y : Fin w.1.card → Values n (Mass F u))
    (z : Fin w.1.card → Echo.Joint F q u n)

include p p' r hV p₂

theorem finite (hz : ∀ i, z i ∈ Echo.space v P P₁ D η) :
    HasSum (gap hA hu h hs w L V P₁ η z)
      (score hA hu h w L P₂ η z - marked hA hu h w L P₁ η z) := by
  choose m c x Y hx he using fun j => Echo.finite (hz j)
  rw [funext he,score_sum,marked_sum,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  let Z := fun i j => (point η (x i j),Y i j)
  rw [funext (gap_sum (η := η) (P₁ := P₁) hA hu h hs w L V c Z)]
  exact hasSum_sum (s := Finset.univ) fun t _ =>
    (price p p' r hA hu h hs w L V hV p₂ (fun j => x j (t j)) (fun j => Y j (t j))
      (fun j => hx j _)).const_smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
