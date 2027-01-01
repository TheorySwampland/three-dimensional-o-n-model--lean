module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Clear


/-! The finite response satisfies the exact parent recursion by additivity on the disjoint child balls and the complementary insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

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
    (L : Layout F u u k) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

variable (hqu : q ≤ u) (x : Fin k → Flow.Slot.Local F q)
    (Y : Fin k → Values n (Mass F u))
    (h : Margin F q v u s a) (hs : ∀ i, s ≤ (L.scale i).val)
    (hq : q < 1/2) {V : Values n (Mass F q)} (hv : Recognizes P₀ D V)

local notation "z₀" => raised hqu x

theorem partition {t : ℝ} (hf : Total.Fits L v) (hvu : v ≤ u)
    (hi : Integrable (D.clipped (join O (L.assemble z₀).val) t)) :
    D.cost P (join O (L.assemble z₀).val) (L.assemble z₀).val.1 (cube v) t = (∫ z in core v L, D.clipped (join O (L.assemble z₀).val) t z) +
      ∑ i, D.cost P (join O (L.assemble z₀).val) (x i).val.1 (Total.ball L v i) t := by
  rw [Data.cost,Total.split L hvu hf hi.integrableOn,count,subtraction]
  simp only [Data.cost,Finset.sum_sub_distrib,add_sub_assoc]
  rfl

def complement (η : Wide) (V : Values n (Mass F q)) :=
  (h.window L hs).window.column η hA hq V (fun i => Power.pure 1 (point η (x i)))

include p p' r ho hp hv in
theorem parent (hf : Total.Fits L v) (hc : Seed.Clearance (h.window L hs).window)
    (hx : ∀ i, Atom v P P₁ D (x i) (Y i)) :
    Tendsto (D.cost P (join O (L.assemble z₀).val) (L.assemble z₀).val.1 (cube v))
      (𝓝[>] 0) (𝓝 (pair (P₁ O) (complement L hA x h hs hq η V +
        ∑ i, insert (η := η) L hA hu (point η ∘ z₀) Y i))) := by
  have h₁ : Simple x := fun i => (hx i).plain
  have h₂ : Simple z₀ := h₁
  have hi := Mark.plain_interior r.fit (ho.join hA (L.assemble z₀)).1
    (hp.join (h₂.assemble L))
  have hg : pair (P₁ O) (complement L hA x h hs hq η V) = ∫ y in core v L, D.density (join O (L.assemble z₀).val) y :=
    (Word.integrate p p' r hA hq x ho (h.window L hs).window hv h.positive hp h₁ hc rfl).2
  rw [pair_add,hg]
  have hh := balls p' r L hA hu ho hp hqu x Y hx
  refine (tendsto_const_nhds.add hh).congr' ?_
  filter_upwards [r.away hi (away L hA ho hp hqu x h)] with t ht
  rw [partition L hqu x hf h.outer.le ht.1,setIntegral_congr_fun (core_measurable _ _) ht.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end
