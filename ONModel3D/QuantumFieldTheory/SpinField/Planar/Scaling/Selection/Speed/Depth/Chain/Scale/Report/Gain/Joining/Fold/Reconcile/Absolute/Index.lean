module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Absolute.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Moment.Word
import Mathlib.Tactic.FieldSimp

/-! Index the declared physical legs of a ready word by the actual list of unshifted measurements. The same order works for the product and for every support test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Absolute

open Critical Network Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Flow.Mark (Leg Book)
open Magnetic.Word.Geometry (Ready scene Allowed)
open QFTInfra.Foundation (Point radius)
open Contact (marks Words)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {d r ρ : Spacing}
    {t : F.Tone} {u : Words t} {ε : ℝ} {m j k n : ℕ}

open Relay.Layout (level mark)
open Location (label)

variable [Fintype κ]

def actual (F : Flow.Frame κ) (r : Spacing) (x : Location.Index b n) : Signal.Mark :=
  mark 0 b.unit (Relay.Layout.level F.ratio r x.index) x.point x.color

theorem rounded (F : Flow.Frame κ) (d r : Spacing) (x : Location.Index b n) :
    point d (label F d r x) = actual F r x := by
  let v := Relay.Layout.level F.ratio r x.index
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change Collision.cell d (0 + (d.val*v.val) • x.point) = 0 + Collision.cell (Relay.Layout.mesh v) x.point
    rw [zero_add,zero_add]
    funext a
    change ⌊((d.val*v.val)*x.point a)/d.val⌋ = ⌊x.point a/v.val⁻¹⌋
    congr 1
    field_simp [d.property.ne',v.property.ne']
  change ⌊(b.unit.val * (d.val * v.val))/d.val⌋₊ = ⌊b.unit.val * v.val⌋₊
  congr 1
  field_simp [d.property.ne']

def Realizes (b : Book κ) (r : Spacing) (t : F.Tone) (j : ℕ) (u : Words t)
    (x : Index (list b t j u) → Location.Index b n) : Prop :=
  ∀ i, label F (Signal.step F j) r (x i) = labels b t (atom b t j u i)

theorem realize {P : ℕ}
    (h : Moment.Known (Location.known F b (Signal.step F j) r n) P (u.map (labels b t))) :
    ∃ x : Index (list b t j u) → Location.Index b n, Realizes b r t j u x := by
  have hx (i : Index (list b t j u)) :
      Location.known F b (Signal.step F j) r n (labels b t (atom b t j u i)) :=
    h.2 _ (Multiset.mem_map.mpr ⟨_,mem i,rfl⟩)
  exact ⟨fun i => (hx i).choose,fun i => (hx i).choose_spec⟩

variable {x : Index (list b t j u) → Location.Index b n}

theorem Realizes.site (h : Realizes b r t j u x) (i) :
    (list b t j u).get i = actual F r (x i) := by
  rw [get,← h i,rounded]

theorem Realizes.product {Ω : Type} (h : Realizes b r t j u x)
    (V : ℕ → Point 2 → Fin 2 → Ω → WordJet.Direction) :
    ((u.map (labels b t)).map (Location.assign F b (Signal.step F j) r n V)).prod =
      ∏ i, V (x i).index (x i).point (x i).color := by
  let g := Location.assign F b (Signal.step F j) r n V ∘ labels b t
  have he (i) : g (atom b t j u i) = V (x i).index (x i).point (x i).color := by
    unfold g
    rw [Function.comp_apply,← h i,Location.assigned]
  rw [Multiset.map_map]
  symm
  refine (prod_congr rfl fun i _ => (he i).symm).trans ?_
  refine (Fintype.prod_equiv (index b t j u) (fun i => g (atom b t j u i))
    (fun i => g (u.toList.get i)) (fun _ => rfl)).trans ?_
  rw [← List.prod_ofFn,List.ofFn_comp' u.toList.get g,List.ofFn_get]
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Absolute
end
