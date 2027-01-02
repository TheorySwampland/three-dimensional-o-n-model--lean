module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Order

/-! Retain an actual numbering of all old and new occurrences.
The product identity below is for the original unshifted leg
measurements and hence the same reference factors as the joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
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
    {z x : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg}

local notation "V" => mixed b t (z-x) (origin t₀-x) r n j i u
local notation "T" => tied F b z (origin t₀) (Signal.step F j) r n
local notation "old" => marks b t₀ j u₀

theorem trace (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : (relabel b t i u).map (Limb.shift x) = u₀.map (lettersAt b t₀) + w) :
    ∃ e : Index old ⊕ Fin w.toList.length ≃ Index V,
      (∀ k, (V).get (e (.inl k)) = (old).get k) ∧
      (∀ k, (V).get (e (.inr k)) = T (w.toList.get k)) := by
  refine partition T ?_
  rw [← old_list hw hr,← Multiset.map_add,← hs,Multiset.map_map]
  rw [mixed,← Multiset.map_coe,Multiset.coe_toList,← Multiset.map_map]
  exact congrArg (fun f => (relabel b t i u).map f)
    (funext fun a => (tied_shift F b z (origin t₀) x (Signal.step F j) r n a).symm)

theorem product (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : (relabel b t i u).map (Limb.shift x) = u₀.map (lettersAt b t₀) + w)
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (M : Signal.Mark → Ω → Direction) :
    let J := joint b t₀ z r n j U M
    place J ((((relabel b t i u).map (Limb.shift x)).map (token Direction)).prod) =
      (∏ k : Index old, M ((old).get k)) * ∏ k, J (w.toList.get k) := by
  intro J
  rw [hs,Multiset.map_add,Multiset.prod_add,map_mul,Multiset.map_map,
    ← Limb.original_read b hw U M hr]
  refine congrArg (_ * ·) ?_
  rw [map_multiset_prod,Multiset.map_map,← List.prod_ofFn,
    ← Function.comp_def J w.toList.get,← List.map_ofFn,List.ofFn_get,← Multiset.prod_coe,
    ← Multiset.map_coe,Multiset.coe_toList]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => Limb.place_token J a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
