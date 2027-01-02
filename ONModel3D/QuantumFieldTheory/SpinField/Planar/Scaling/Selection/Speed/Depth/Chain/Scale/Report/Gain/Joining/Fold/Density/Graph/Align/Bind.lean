module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Assign
public import Mathlib.Logic.Equiv.Sum

/-! A single numbering places all old occurrences first, followed
by each registered terminal reading and the remaining exterior
marks. The product is in the actual ambient table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network Finset
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book token)
open QFTInfra.Foundation (Point)
open WordJet (Direction)
open Limb (tied lettersAt origin joint place)
open Contact (marks Words)
open Survey (Index)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {F : Frame κ} {j n : ℕ} {i : ℤ}
    {t t₀ : F.Tone} {u : Words t} {u₀ : Words t₀} {ε : ℝ}
    {z x : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg} {p : Site}

local notation "V" => mixed b t (z-x) (origin t₀-x) r n j i u
local notation "T" => tied F b z (origin t₀) (Signal.step F j) r n
local notation "A" => marks b t₀ j u₀
local notation "I" => Front F b z r n j w
local notation "E" => Rest F b z r n j w

theorem bind (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : (relabel b t i u).map (Limb.shift x) = u₀.map (lettersAt b t₀) + w)
    (hc : p = Collision.cell (Signal.step F j) (z-origin t₀))
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (M : Signal.Mark → Ω → Direction) :
    let J := joint b t₀ z r n j U M
    ∃ e : Index A ⊕ I ⊕ E ≃ Index V,
      (∀ k, (V).get (e (.inl k)) = (A).get k) ∧
      (∀ k, (V).get (e (.inr (.inl k))) =
        Relay.Layout.mark p b.unit (Relay.Layout.level F.ratio r (label k).index)
          (label k).point (label k).color) ∧
      (∀ k, (V).get (e (.inr (.inr k))) = T (w.toList.get k.val)) ∧
      place J ((((relabel b t i u).map (Limb.shift x)).map (token Direction)).prod) =
        (∏ k : Index A, M ((A).get k)) *
        (∏ k : I, U (label k).index (label k).point (label k).color) *
        (∏ k : E, M ((V).get (e (.inr (.inr k))))) := by
  intro J
  obtain ⟨e,he,ht⟩ := trace hw hr hs
  let f := (Equiv.sumCongr (Equiv.refl (Index A))
    (Equiv.sumCompl (registered F b z r n j w))).trans e
  have ha (k : E) : (V).get (f (.inr (.inr k))) = T (w.toList.get k.val) := ht _
  refine ⟨f,fun k => he k,?_,ha,?_⟩
  · intro k
    change (V).get (e (.inr k.val)) = _
    rw [ht,← label_eq k,Limb.tied_label,hc]
  rw [product hw hr hs U M,mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (registered F b z r n j w)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => front_read U M k) ?_
  exact prod_congr rfl fun k _ => (rest_read U M k).trans (congrArg M (ha k).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
