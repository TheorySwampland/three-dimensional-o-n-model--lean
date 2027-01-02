module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Offset.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Bind
import Mathlib.Tactic.Abel

/-! Only the registered marks use the new grid center. In
particular every old occurrence retains its original position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book)
open QFTInfra.Foundation (Point)
open Limb (lettersAt origin known lattice)
open Contact (marks Words)
open Survey (Index)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {j n : ℕ} {i : ℤ}
    {t t₀ : F.Tone} {u : Words t} {u₀ : Words t₀} {ε : ℝ}
    {z x : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg}

theorem shift (F : Frame κ) (b : Book κ) (z z₀ x : Point 2) (d r : Spacing) (n : ℕ)
    (e : Site) (a : Leg) :
    tied F b z z₀ d r n e (Limb.shift x a) = tied F b (z-x) (z₀-x) d r n e a := by
  have h : known F b z d r n (Limb.shift x a) = known F b (z-x) d r n a := by
    rw [known,known,show Limb.shift (-z) (Limb.shift x a) = Limb.shift (-(z-x)) a from
      Prod.ext (by change -z+(x+a.1) = -(z-x)+a.1; abel) rfl]
  rw [tied,tied,h,tied_shift]
  simp only [lattice,Limb.shift,show x+a.1-z₀ = a.1-(z₀-x) by abel]

variable (e : Site)
local notation "V" => mixed b t (z-x) (origin t₀-x) r n j i u e
local notation "T" => tied F b z (origin t₀) (Signal.step F j) r n e
local notation "A" => marks b t₀ j u₀

theorem trace (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : (relabel b t i u).map (Limb.shift x) = u₀.map (lettersAt b t₀) + w) :
    ∃ f : Index A ⊕ Fin w.toList.length ≃ Index V,
      (∀ k, (V).get (f (.inl k)) = (A).get k) ∧
      (∀ k, (V).get (f (.inr k)) = T (w.toList.get k)) := by
  have ho : (u₀.map (lettersAt b t₀)).map T = (A : Multiset Signal.Mark) := by
    rw [← old_list hw hr,Multiset.map_map,Multiset.map_map]
    refine Multiset.map_congr rfl fun q hq => ?_
    have hn : ¬ known F b z (Signal.step F j) r n (lettersAt b t₀ q) :=
      fun h => (hr _ hq).not_ge (Limb.known_radius h)
    rw [Function.comp_apply,Function.comp_apply,tied,ite_eq_right hn,
      Limb.tied,ite_eq_right hn]
  refine partition T ?_
  rw [← ho,← Multiset.map_add,← hs,Multiset.map_map]
  rw [mixed,← Multiset.map_coe,Multiset.coe_toList,← Multiset.map_map]
  exact congrArg (fun f => (relabel b t i u).map f)
    (funext fun a => (shift F b z (origin t₀) x (Signal.step F j) r n e a).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset
end
