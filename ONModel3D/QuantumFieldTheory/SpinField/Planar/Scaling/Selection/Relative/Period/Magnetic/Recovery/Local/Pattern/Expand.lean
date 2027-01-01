module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Price


/-! Distribute the packed word and both kinds of response over finite expansions of the ordinary word pairs. -/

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
    (z : Fin w.1.card → J)

variable {m : Fin w.1.card → ℕ} (c : (i : Fin w.1.card) → Fin (m i) → ℝ)
    (Z : (i : Fin w.1.card) → Fin (m i) → Echo.Joint F q u n)

local notation "batch" => (fun i => ∑ j, c i j • Z i j)

def rate (T : Values n (Mass F u →L[ℝ] ℝ)) (L : Dual ℝ (Jet ℂ n)) : Mass F u →L[ℝ] ℝ :=
  ∑ j, L (basis n j) • T j

theorem rate_eq (T : Values n (Mass F u →L[ℝ] ℝ)) (L : Dual ℝ (Jet ℂ n)) (y : Mass F u) :
    rate T L y = L (Full.testAt T y) := by
  simp only [rate,_root_.sum_apply,_root_.smul_apply,Full.testAt,evaluate,map_sum,map_smul,
    smul_eq_mul,ContinuousLinearMap.apply_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem packed_sum :
    packed hA hu h w η batch =
      ∑ t : ∀ i, Fin (m i), (∏ i, c i (t i)) • packed hA hu h w η (fun i => Z i (t i)) :=
  Echo.distribute c Z (fun _ => Echo.primary η h₂) ((Chamber.layout G hu).product η hA hu)

theorem score_sum :
    score hA hu h w L P₂ η batch =
      ∑ t : ∀ i, Fin (m i), (∏ i, c i (t i)) • score hA hu h w L P₂ η (fun i => Z i (t i)) := by
  let l := L.comp ((Jet.dot (F := ℂ) n).restrictScalars ℝ)
  have hh (z : Fin w.1.card → J) :
      score hA hu h w L P₂ η z = rate (P₂ Placement.empty) l (packed hA hu h w η z) :=
    (rate_eq (P₂ Placement.empty) l (packed hA hu h w η z)).symm
  simp_rw [hh,packed_sum,map_sum,map_smul]

theorem marked_sum :
    marked hA hu h w L P₁ η batch =
      ∑ t : ∀ i, Fin (m i), (∏ i, c i (t i)) • marked hA hu h w L P₁ η (fun i => Z i (t i)) := by
  simp only [marked,Echo.child_sum,Level.pair_sum,Level.pair_smul,map_sum,map_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]

theorem strip_sum_graph (i : Site) :
    stripGraph hA hu h hs w V η batch i =
      ∑ t : ∀ j, Fin (m j), (∏ j, c j (t j)) •
        stripGraph hA hu h hs w V η (fun j => Z j (t j)) i := by
  let T := h.margin.stripWindow hu hs w i
  have he (z : Fin w.1.card → J) :
      stripGraph hA hu h hs w V η z i =
        fun l => (T.product η hA h₁).curryLeft (V l) (fun j => (z j).1) := by
    unfold stripGraph Window.column
    rw [← funext (T.product_apply η hA h₁),Level.front]
    rfl
  simp_rw [he]
  funext l
  rw [Finset.sum_apply]
  exact Echo.distribute c Z (fun _ => ContinuousLinearMap.fst ℝ _ _)
    ((T.product η hA h₁).curryLeft (V l))

theorem gap_sum (i : Site) :
    gap hA hu h hs w L V P₁ η batch i =
      ∑ t : ∀ j, Fin (m j), (∏ j, c j (t j)) •
        gap hA hu h hs w L V P₁ η (fun j => Z j (t j)) i := by
  simp only [gap,strip_sum_graph,Level.pair_sum,Level.pair_smul,map_sum,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
