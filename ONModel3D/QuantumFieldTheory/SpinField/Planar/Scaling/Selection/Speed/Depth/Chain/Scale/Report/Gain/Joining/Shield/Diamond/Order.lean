module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Pair

/-! The recursive scalar is unchanged by the original numbering of the legal input. At any positive depth one may open any simultaneously obstructing chain at its first obstructing level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}
variable {T : Tuning κ} {K : ℝ}
open Transfer (Values openValue)
variable {W V : Values} {d : Transfer.Vector F} {D : Transfer.Dual F}

variable (hs : Contact.Setup F T u)
include hs

theorem clear (W : Values) (d : Transfer.Vector F) (D : Transfer.Dual F)
    (hV : Natural F u r X V) (R : Ready F u r X q n w) (S : Ready F u r X q n v)
    (hw : tag (w,q) ∉ F.blocked) (hv : tag (v,q) ∉ F.blocked) (he : nodes w = nodes v) :
    openValue F W d D n V w q = openValue F W d D n V v q := by
  rw [Transfer.open_clear _ _ _ _ _ hw,Transfer.open_clear _ _ _ _ _ hv,Transfer.plain,
    Transfer.plain]
  refine tsum_congr fun m => congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  rw [Transfer.connected,Transfer.connected,
    hV _ _ (R.shoots hs hw i m) (S.shoots hs hv i m) (by rw [nodes_join,nodes_join,he]),
    hV _ _ R.registered.1 S.registered.1 he]

theorem step (hW : Natural F u r X W) (h : Stable u r X q W d D n)
    (h' : Selectable u r X q W d D n) : Stable u r X q W d D (n+1) := by
  intro V hV w v R S he
  by_cases hw : tag (w,q) ∈ F.blocked
  · obtain ⟨g,hg,_⟩ := selected hw
    have hh : g.item ∈ nodes v := he ▸ hg
    rw [h' _ hV _ R g hg,h' _ hV _ S g hh]
    refine sum_congr rfl fun b _ => ?_
    rw [Gate.fee_eq hs R S hg hh he hW hV D b,
      h _ (Gate.test_natural hW hV g b) _ _ (R.follow hs hg b) (S.follow hs hh b)
        (Gate.follow_eq hs R S hg hh he b)]
  have hv : tag (v,q) ∉ F.blocked := by
    intro hv
    obtain ⟨g,hg,_⟩ := selected hv
    exact hw (Gate.blocked (g := g) (he.symm ▸ hg))
  exact clear hs W d D hV R S hw hv he

theorem selectable_zero (u' : Finset Site) (q : Flow.Sphere) (W : Values)
    (d : Transfer.Vector F) (D : Transfer.Dual F) :
    Selectable u r u' q W d D 0 := by
  intro V _ w R g hg
  obtain ⟨h,hh,he⟩ := selected (Gate.blocked hg)
  by_cases he' : g = h
  · subst h
    exact Gate.raw hg he W V d D 0
  have p := adjacent hs.fit R.buffer hg hh he'
  have S := R.follow hs hg none
  exact False.elim (S.zero hs (Gate.blocked (g := h) (p.survives R.buffer.legal hg hh none)))

theorem selectable_step (hW : Natural F u r X W) (h : Stable u r X q W d D n)
    (h' : Selectable u r X q W d D n) : Selectable u r X q W d D (n+1) := by
  intro V hV w R g hg
  obtain ⟨g',hg',he⟩ := selected (Gate.blocked hg)
  rw [Gate.raw hg' he W V d D (n+1)]
  by_cases he' : g' = g
  · rw [he']
  exact (adjacent hs.fit R.buffer hg' hg he').swap_value hs hW hV R hg' hg h' h

theorem order (hW : Natural F u r X W) (d : Transfer.Vector F) (D : Transfer.Dual F)
    (q : Flow.Sphere) (n : ℕ) :
    Stable u r X q W d D n ∧ Selectable u r X q W d D n := by
  induction n with
  | zero =>
    refine ⟨?_,selectable_zero hs X q W d D⟩
    exact fun _ hV _ _ R S he => clear hs W d D hV R S (R.zero hs) (S.zero hs) he
  | succ n ih =>
    exact ⟨step hs hW ih.1 ih.2,selectable_step hs hW ih.1 ih.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
