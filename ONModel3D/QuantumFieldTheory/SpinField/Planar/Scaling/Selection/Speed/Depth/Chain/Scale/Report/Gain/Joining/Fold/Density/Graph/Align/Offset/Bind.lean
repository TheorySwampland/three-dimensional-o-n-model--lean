module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Offset.Trace

/-! The actual grid center is used in the layout of each inner
observation. Exterior readings, including repeated occurrences of
an unregistered mark, remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset

open Critical Network Finset
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book token)
open QFTInfra.Foundation (Point)
open WordJet (Direction)
open Limb (lettersAt origin joint place)
open Contact (marks Words)
open Survey (Index)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {F : Frame κ} {j n : ℕ} {i : ℤ}
    {t t₀ : F.Tone} {u : Words t} {u₀ : Words t₀} {ε : ℝ}
    {z x : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg} {p e : Site}

local notation "V" => mixed b t (z-x) (origin t₀-x) r n j i u e
local notation "A" => marks b t₀ j u₀
local notation "I" => Front F b z r n j w
local notation "E" => Rest F b z r n j w

theorem bind (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : (relabel b t i u).map (Limb.shift x) = u₀.map (lettersAt b t₀) + w)
    (hc : p = e + Collision.cell (Signal.step F j) (z-origin t₀))
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (M : Signal.Mark → Ω → Direction) :
    let J := joint b t₀ z r n j U M
    ∃ f : Index A ⊕ I ⊕ E ≃ Index V,
      (∀ k, (V).get (f (.inl k)) = (A).get k) ∧
      (∀ k, (V).get (f (.inr (.inl k))) =
        Relay.Layout.mark p b.unit (Relay.Layout.level F.ratio r (label k).index)
          (label k).point (label k).color) ∧
      (∀ k, (V).get (f (.inr (.inr k))) =
        Limb.lattice (Signal.step F j) (origin t₀) (w.toList.get k.val)) ∧
      place J ((((relabel b t i u).map (Limb.shift x)).map (token Direction)).prod) =
        (∏ k : Index A, M ((A).get k)) *
        (∏ k : I, U (label k).index (label k).point (label k).color) *
        (∏ k : E, M ((V).get (f (.inr (.inr k))))) := by
  intro J
  obtain ⟨d,hd,ht⟩ := trace e hw hr hs
  let f := (Equiv.sumCongr (Equiv.refl (Index A))
    (Equiv.sumCompl (registered F b z r n j w))).trans d
  have ha (k : E) : (V).get (f (.inr (.inr k))) =
      Limb.lattice (Signal.step F j) (origin t₀) (w.toList.get k.val) := by
    change (V).get (d (.inr k.val)) = _
    have hn : ¬ Limb.known F b z (Signal.step F j) r n (w.toList.get k.val) := k.property
    rw [ht,tied,ite_eq_right hn]
  refine ⟨f,fun k => hd k,?_,ha,?_⟩
  · intro k
    change (V).get (d (.inr k.val)) = _
    have hh : Limb.known F b z (Signal.step F j) r n (w.toList.get k.val) := k.property
    rw [ht,tied,ite_eq_left hh,← label_eq k,Limb.tied_label,hc]
    simp only [Reconcile.Shift.move,Relay.Layout.mark,Relay.Layout.point,add_assoc]
  rw [product hw hr hs U M,mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (registered F b z r n j w)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => front_read U M k) ?_
  refine prod_congr rfl fun k _ => ?_
  have hn : ¬ Limb.known F b z (Signal.step F j) r n (w.toList.get k.val) := k.property
  rw [ha,rest_read U M k,Limb.tied,ite_eq_right hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset
end
