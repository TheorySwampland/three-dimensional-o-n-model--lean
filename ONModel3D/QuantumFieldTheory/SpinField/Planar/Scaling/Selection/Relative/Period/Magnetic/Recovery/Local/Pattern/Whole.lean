module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Occupied


/-! Sum the occupied finite parts and the physically uncovered integral. Their common cutoff recovers the high-order stationary derivative. -/

@[expose] public section
noncomputable section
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

theorem size :
    (points (I := I) x).1 = ∑ j, (x j).val.1 :=
  Echo.count_stack (fun j => place (site I j) ⟨1,one_pos⟩ (x j).val)

theorem partition (hv : v ≤ 1/2) {t : ℝ}
    (hi : Integrable (D.clipped (points (I := I) x) t)) :
    (∫ z, D.clipped (points (I := I) x) t z) -
        D.subtraction P (points (I := I) x) (points (I := I) x).1 t =
      (∫ z in outside v I, D.clipped (points (I := I) x) t z) +
        ∑ j, D.cost P (points (I := I) x) (x j).val.1 (Metric.ball (site I j) v) t := by
  rw [cover I hv hi,size,Echo.subtraction]
  simp only [Data.cost,Finset.sum_sub_distrib,add_sub_assoc]

include hA hu B₀ hqu r

theorem integrable (hx : Simple x) (hv : q < v) :
    IntegrableOn (D.density (points (I := I) x)) (outside v I) :=
  r.remote (measurable_outside _ _)
    (Mark.plain_interior r.fit (valid hu B₀ hqu x).1 (plain x hx)) (away hA x hv)

include p' in
theorem whole (hv : q < v) (hvu : v < u)
    (hx : ∀ j, Atom v P P₁ D (x j) (Y j)) :
    (∫ z in outside v I, D.density (points (I := I) x) z) +
      pair (P₁ Placement.empty) (∑ j, Echo.insert (η := η)
        (B₀.layout hu) hA hu (point η ∘ raised hqu x) Y j) =
      Jet.dot n (H ((B₀.layout hu).assemble (raised hqu x)).val) := by
  have hw := valid hu B₀ hqu x
  have hp := plain x (fun i => (hx i).plain)
  have hi := Mark.plain_interior r.fit hw.1 hp
  have hh := r.whole _ hw hp
  rw [← packed_high r hu B₀ hqu x]
  refine tendsto_nhds_unique ?_ hh
  refine ((occupied p' r hA hu B₀ hqu x Y hx).const_add _).congr' ?_
  filter_upwards [r.away hi (away hA x hv)] with t ht
  rw [partition x (hvu.trans hu).le ht.1,
    setIntegral_congr_fun (measurable_outside _ _) ht.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
