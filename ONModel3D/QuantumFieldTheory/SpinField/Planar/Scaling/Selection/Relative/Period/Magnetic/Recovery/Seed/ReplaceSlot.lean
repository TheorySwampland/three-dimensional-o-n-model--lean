module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Harvest

/-! Replace a distinguished ordinary descendant by its coupled insertion, leaving all other occupied slots at their original letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

open Recovery.Local (Window Margin)
open Recovery.Local.Grid (selected mem_selected)
open Flow.Slot (scale Room)
open Filter
variable {Q : Probes n F q} {γ : ℝ} {r : Room F q η γ}
    {H : (↥D → J) → Jet ℂ n} {p : ℕ}

open Recovery.Local (cube core)
variable [Nonempty J] (hp : Full.Chart η P R) (g₀ : Full.Chart η Q R)
    (hr : Initial.Place.Invariant F R)
    (h : Stable η r.fit.one r.upper U Q K l)
    (hm : Margin F q v u s a)
    (hg : Prepared F q m p t a D d) {i : Site}

variable {A : Layout F u u k} {s₀ : Fin k → Site}
    {Z : Values n (J → Mass F u)}
    (hz : ∀ j c, Z j c = widen (hm.inner.trans hm.outer).le η (U j c))

omit [Nonempty J] in
include hp g₀ hr h hg hm hz in
theorem marked_slot (hi : Local.Grid.point (pitch m d) i ∈ cube v)
    (hu : u < 1/2) (he : GridLaw F e)
    (hc : ∀ j, A.center j = e • embed (s₀ j))
    (hs : ∀ j, (A.scale j).val * pitch m d = e)
    (ht : UnionOf s₀ (fun _ => crown m l d) X)
    (w : Fin k → J) (j : Fin k) :
    Displays η r.fit.one r.upper U P e (X ∪ StatisticalMechanics.move (s₀ j + i) D)
      (fun z => translated H (s₀ j + i) z *
        ∏ t, emission K n l d (w t) (fun y => z (s₀ t + y)))
      (multiply n (A.product η r.fit.one hu) (Function.update (fun t => letter Z (w t)) j
        (rawAt K l d η r.fit.one r.upper U H i (w j) u))) := by
  let b := fun t => emission K n l d (w t)
  refine Displays.stack hp hp hr h.positive hu (c₀ := fun _ => pitch m d)
    he hc hs (ht.patch j i D) (patch j (translated H i) b) _ ?_
    (fun z => (patch_product j H b i z).symm)
  intro t
  by_cases ht : t = j
  · subst t
    rw [Function.update_self,Function.update_self]
    have h₁ : patch j (translated H i) b j = coupled K l d H i (w j) := by
      funext z; rw [patch,ite_eq_left rfl]; rfl
    rw [h₁]
    exact raw_point (r := r) hp g₀ hr h hm hg hi (w j)
  rw [Function.update_of_ne ht,Function.update_of_ne ht]
  have h₁ : patch j (translated H i) b t = b t := by
    funext z; rw [patch,ite_eq_right (Ne.symm ht),one_mul]
  have h₂ : letter Z (w t) =
      fun k => widen (hm.inner.trans hm.outer).le η (letter U (w t) k) :=
    funext fun k => hz k _
  rw [h₁,h₂]
  exact elevated hp g₀ hr h _ d (w t)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
