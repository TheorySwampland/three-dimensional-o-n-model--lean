module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink


/-! Changing the placement inside the head slot moves the center
in original coordinates. No change of price survives the composition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Point

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


open Flow.Slot (point)
open Initial (Tested Separate product_tested)
open Placement (stack place)
open Function (update update_self update_of_ne)

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    {P Q : Layout F q u (k+1)}

variable (h : Window F q u k S a) (V : Values n (Mass F q)) (W : Fin k → Values n (Mass F q))
    {c : Spacing} (hc : c.val ≤ a.val) (hp : ∃ j : ℤ, c.val = F.period^j)
    (h₀ : 0 ≤ q)

theorem placed (R : Layout F q q 1) (y z : S) (hz : z.val = y.val + a.val • R.center 0)
    (hs : c.val = a.val * (R.scale 0).val) :
    h.atPoint η hA hq (fun i => R.product η hA hq (fun _ => V i)) W y =
      (h.narrow h₀ hc hp).atPoint η hA hq V W z := by
  let g := h.narrow h₀ hc hp
  have hh : (g.layout z).center 0 = (h.layout y).center 0 +
      ((h.layout y).scale 0).val • R.center 0 := by
    rw [g.head,h.head,h.aperture,hz,smul_add,smul_smul]; rfl
  have hd : ((g.layout z).scale 0).val =
      ((h.layout y).scale 0).val * (R.scale 0).val := by
    rw [g.aperture,h.aperture,hs,mul_assoc]; rfl
  have hf := compose_product η hA hq R hh hd
    (fun i => (g.tail z i).trans (h.tail y i).symm)
    (fun i => (g.fixed z i).trans (h.fixed y i).symm)
  funext i
  refine Finset.sum_congr rfl fun σ _ => ?_
  let x := fun j => (Fin.cons V W : Fin (k+1) → Values n (Mass F q)) j (σ j)
  refine congrArg (component i (factor σ) • ·) (Eq.trans ?_ (hf x))
  refine congrArg _ (funext fun j => ?_)
  cases j using Fin.cases with
  | zero => rw [Function.update_self]; rfl
  | succ j => rw [Function.update_of_ne j.succ_ne_zero]; rfl

def single (q : ℝ) (F : Network.Flow.Frame κ) (m : ℕ) (hp : 0 ≤ q) : Layout F q q 1 where
  center _ := 0
  scale _ := Flow.Slot.scale F m
  small _ := Flow.Slot.scale_le_one F m
  period _ := ⟨_,Flow.Slot.scale_lattice F m⟩
  inside _ := by
    rw [norm_zero,zero_add]
    exact mul_le_of_le_one_left hp (Flow.Slot.scale_le_one F m)
  apart i j he := (he (Subsingleton.elim i j)).elim

variable {γ : ℝ} (r : Flow.Slot.Room F q η γ)

theorem single_atom (m : ℕ) (w : Flow.Slot.Local F q) :
    (single q F m h₀).assemble (fun _ => w) = Initial.Window.reduced r m w := by
  refine Subtype.ext ?_
  change stack _ = _
  rw [stack_one]
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  let t := (w.val.2 i).scale (Flow.Slot.scale F m)
  change Placement.shift 0 t = t
  cases t <;> simp [Placement.shift]

theorem single_eq (m : ℕ) (M : Mass F q) :
    (single q F m h₀).product η hA hq (fun _ => M) = Initial.Window.shrink r m M := by
  refine N.ext fun t => ?_
  refine congrFun ((unary η hA hq _ t).ext_point η (Initial.Window.shrink_tested r m t) ?_) M
  intro w
  rw [Layout.product_point _ η hA hq (fun _ => w),single_atom η h₀ r,
    Initial.Window.shrink_point]

theorem shrink (m : ℕ) (y : S) (hs : c.val = a.val * (Flow.Slot.scale F m).val) :
    h.atPoint η hA hq (fun i => Initial.Window.shrink r m (V i)) W y =
      (h.narrow h₀ hc hp).atPoint η hA hq V W y := by
  simp_rw [← single_eq η hA hq h₀ r m]
  exact placed η hA hq h V W hc hp h₀ (single q F m h₀) y y
    (by change _ = _ + _ • (0 : Point 2); rw [smul_zero,add_zero]) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Point
end
