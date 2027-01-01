module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Whole


/-! An original single leg admits a finite response in the full letter cube. The reference term is calculated at its original unit even when the representative is placed inside a smaller sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} {d : Jet ℂ n}
    {X : Values n (Mass F q)}
    (a : Aperture F q v u k)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (h : Room F u η γ) (b : Flow.Slot.Placement F u)
    (p : Full.Chart η P₀ P) (p' : Full.Chart η P₁ P)
    (r : Rule F P H D) (hd : Charged F P D d) (hv : Recognizes P₀ D X)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)


variable (i : Fin 2)
local notation "W" => attach O i F.ends.unit


def time (F : Network.Flow.Frame κ) (v : ℝ) (m : ℕ) :=
  edge F.ratio.val (tip F v) m / F.ends.unit.val

theorem time_limit (F : Network.Flow.Frame κ) (hv : 0 < v) :
    Tendsto (time F v) atTop (𝓝[>] 0) :=
  cutoff (one_lt_pow₀ F.period_gt F.long_pos) (tip_pos F hv) F.ends.unit.property

def innerCost (F : Network.Flow.Frame κ) (v : ℝ) (P : Family → Jet ℂ n)
    (D : Data n) (O : Family) (i : Fin 2) (t : ℝ) :=
  (∫ z in block F v t, D.density (attach O i F.ends.unit) z) -
    D.subtraction P (attach O i F.ends.unit) 1 t

include ho hp h b r

theorem finite (hv : 0 < v) (hu : v < u) :
    ∃ z, Tendsto (innerCost F v P D O i) (𝓝[>] 0) (𝓝 z) := by
  let l : Fin W.1 := Fin.natAdd O.1 (0 : Fin 1)
  have hl : W.2 l = .inl (0,F.ends.unit,i) := Fin.append_right O.2 (fun _ : Fin 1 => (Sum.inl (0,F.ends.unit,i) : Item)) 0
  have hw : Initial.Place.Valid F W := ho.join h.fit.one (h.centerLeg b i)
  have he (j : Fin (O.1+1)) (hj : j ≠ Fin.natAdd O.1 (0 : Fin 1)) :
      tip F v < ‖(0 : Point 2) - (Fin.append O.2
        (fun _ : Fin 1 => (Sum.inl (0,F.ends.unit,i) : Item)) j).center‖ := by
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,zero_sub,norm_neg]
      exact (tip_lt F hv).trans (hu.trans (Word.outside_norm ho (hv.trans hu) hp h.fit.one j))
    | right j =>
      exact (hj (congrArg (Fin.natAdd O.1) (Subsingleton.elim j 0))).elim
  have ht := r.contact W hw (hp.join (fun _ => rfl)) l _ (tip_pos F hv) (fun j hj => by
    rw [hl]; exact he j hj)
  have he' : (W.2 l).center = 0 := congrArg Item.center hl
  have hx : (W.2 l).first = F.ends.unit.val := congrArg Item.first hl
  simp only [he',hx,zero_add] at ht
  exact ht

theorem tends (hv : 0 < v) (hu : v < u) {z : Jet ℂ n}
    (hz : Tendsto (innerCost F v P D O i) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (D.cost P W 1 (cube v)) (𝓝[>] 0)
      (𝓝 ((∫ y in rest F v, D.density W y) + z)) := by
  refine (hz.const_add _).congr' ?_
  filter_upwards [decomposed h b r ho hp i hv hu] with t ht
  rw [Data.cost,innerCost,ht,add_sub_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
