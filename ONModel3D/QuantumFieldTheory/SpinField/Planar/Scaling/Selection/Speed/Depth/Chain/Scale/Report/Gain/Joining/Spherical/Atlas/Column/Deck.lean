module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Site

/-! The mixed graph contributed by a site and the product of its
tokens in the common chart. The physical shift acts on the whole product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mark (Leg token)
open Finset
open scoped Classical

namespace Resolution
variable (s : Resolution) (m : ℕ) (i : Fin (s.count m))

open Column (windowRadius)

def post (x : Leg) :=
  Mixed.leg (s.normal m i) north (s.pinned m i x.1 x.2.1 x.2.2)

def deck (w : Family) := ∏ j, token ℝ (s.post m i (w.2 j).pin)

theorem deck_join (v w : Family) :
    s.deck m i (join v w) = s.deck m i v * s.deck m i w := by
  unfold deck join
  rw [Fin.prod_univ_add]
  simp

theorem deck_stack {n : ℕ} (w : Fin n → Family) :
    s.deck m i (Placement.stack w) = ∏ j, s.deck m i (w j) := by
  induction n with
  | zero =>
    rw [prod_of_isEmpty]
    exact prod_of_isEmpty (ι := Fin 0) _
  | succ n ih =>
    rw [Placement.stack,deck_join,Fin.prod_univ_succ,ih]

theorem deck_shift (w : Family) :
    Mark.affine ℝ (origin,windowRadius) (s.deck m i w) = ∏ j, token ℝ (s.shifted m i (w.2 j).pin) := by
  simp only [deck,map_prod,Mark.affine_token]
  rfl

def insertItem : Item → Item := Sum.map (fun x => s.pinned m i x.1 x.2.1 x.2.2)
  (fun x => (s.localAt m i x.1,s.pitch m windowRadius * x.2.1,x.2.2))

def sample (w : Family) : Mixed.Graph :=
  Mixed.Graph.single (s.normal m i) (s.normal_unit m i)
    ⟨w.1,s.insertItem m i ∘ w.2⟩

theorem plain_sample {κ : Type} [Fintype κ] {F : Frame κ} (h : Fit F)
    (b : Mark.Book κ) (φ : Mark.Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ)) (w : Family) (hw : Plain w) :
    (s.sample m i w).value north b φ D F = φ (s.deck m i w) := by
  have hp : Plain (s.sample m i w).word := by
    intro j
    change (s.insertItem m i (w.2 j)).marks = 0
    exact Eq.trans (show _ = (w.2 j).marks by cases w.2 j <;> rfl) (hw j)
  rw [(s.sample m i w).plain north b φ D h ((s.sample m i w).preserves north hp)]
  refine congrArg φ (prod_congr rfl fun j _ => ?_)
  change token ℝ (Mixed.item (s.normal m i) north (s.insertItem m i (w.2 j))).pin =
    token ℝ (s.post m i (w.2 j).pin)
  cases w.2 j <;> rfl

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
