module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! The local sine reader with increased cost uses exactly the same placement.
Equality can therefore be checked before summation on individual plain graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Atlas.Column
open Filter Finset MeasureTheory
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}

def charge (F : Frame κ) (D : Spacing) : Frame κ :=
  {F with cost := D.val, cost_pos := D.property}

variable (t : Kit F u Δ η) (D : Spacing) (θ : Wide) (hl : Placement.loss F θ.val ≤ t.σ)

def charged (hl : Placement.loss F θ.val ≤ t.σ) : Kit (charge F D) u Δ θ where
  q := t.q
  σ := t.σ
  layout := ⟨t.layout.protect,t.layout.small,t.layout.inner,t.layout.fraction,
    t.layout.pos,t.layout.apart,t.layout.room⟩
  pos := t.pos
  dimension := t.dimension
  room := t.room
  loss := hl

def Matches (η : Wide) (D : Spacing) (θ : Wide) (x : Mass F u) (y : Mass (charge F D) u) :=
  ∀ L : Table.Map (Local F u), ∀ R : Table.Map (Local (charge F D) u),
    (∀ w : Local F u, Plain w.val → N.eval _ (point η w) L =
      N.eval _ (point (F := charge F D) θ w) R) → N.eval _ x L = N.eval _ y R

theorem mode_matches (i : Fin 2) (e : Freq) {δ : ℝ} (hδ : |δ-Δ| ≤ t.σ) :
    Matches η D θ (t.mode i e δ) ((charged t D θ hl).mode i e δ) := by
  intro L R h
  refine ((t.exists_mode i e).choose_spec.2 δ hδ L).unique
    (((charged t D θ hl).exists_mode i e).choose_spec.2 δ hδ R |>.congr_fun ?_)
  intro k
  refine congrArg (_ * ·) (sum_congr rfl fun c _ => integral_congr_ae (.of_forall fun x => ?_))
  dsimp only [Initial.Layout.reading]
  split
  · rename_i hx
    have hp : Plain (t.layout.diagram c x).val := by
      rw [t.layout.diagram_val c hx]
      exact fun _ => rfl
    have hx' : Initial.Good (charged t D θ hl).q x := hx
    rw [h _ hp,ite_eq_left hx']
    rfl
  rename_i hx
  have hx' : ¬Initial.Good (charged t D θ hl).q x := hx
  rw [ite_eq_right hx']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
