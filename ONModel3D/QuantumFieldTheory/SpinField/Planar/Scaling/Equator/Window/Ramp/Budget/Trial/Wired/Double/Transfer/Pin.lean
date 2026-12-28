module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Shield

/-! Graph comparisons for the two charges located at the wired vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge
open Thermal.Length Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (four_formula)

open Thermal.Ring.Lattice.Certificate (fourier_loops)

variable {V W E D : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq W]

/-- The two positive charges follow the wired vertex itself.
This comparison also applies to an empty original pin set. -/
theorem diagonal_embedding (g : Bridge.Graph V E) (G : Bridge.Graph W D)
    (ι : V → W) (κ : E ↪ D)
    (hl : ∀ e, G.left (κ e) = ι (g.left e)) (hr : ∀ e, G.right (κ e) = ι (g.right e))
    (hJ : ∀ e, g.coupling e ≤ G.coupling (κ e)) {S : Finset V} {T : Finset W}
    (hs : ∀ i ∈ S, ι i ∈ T) (x : V) :
    diagonal g S x ≤ diagonal G T (ι x) := by
  let π (y : Option V) := y.bind (oneRoot T ∘ ι)
  have hw (i : V) : π (oneRoot S i) = oneRoot T (ι i) := by
    by_cases hi : i ∈ S
    · simp [π,oneRoot,hi,hs i hi]
    · simp [π,oneRoot,hi]
  simp only [diagonal,four_formula,Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
  refine Exterior.edges (identify g (oneRoot S)) (identify G (oneRoot T)) π κ
    (fun e => ?_) (fun e => ?_) hJ _ _ ?_
  · simp only [identify,Function.comp_apply,hl,hw]
  · simp only [identify,Function.comp_apply,hr,hw]
  intro z
  change z none * z none / (z (π (oneRoot S x)) * z (π (oneRoot S x))) = _
  rw [hw]
  rfl

/-- All edges strictly inside the wired set become loops. Keeping
the boundary incidences leaves the same external charges at the root. -/
theorem diagonal_shrink (g : Bridge.Graph V E) {B T : Finset V} (hs : T ⊆ B)
    (hl : ∀ e, g.left e ∈ B → g.right e ∉ B → g.left e ∈ T)
    (hr : ∀ e, g.right e ∈ B → g.left e ∉ B → g.right e ∈ T)
    (x : V) (hx : x ∉ B) : diagonal g B x ≤ diagonal g T x := by
  let G := identify g (oneRoot B)
  let H := identify g (oneRoot T)
  let J (e : E) := if g.left e ∈ B ∧ g.right e ∈ B then 0 else g.coupling e
  have hj (e : E) : 0 ≤ J e ∧ J e ≤ g.coupling e := by
    unfold J
    split
    · exact ⟨le_rfl,g.nonneg e⟩
    · exact ⟨g.nonneg e,le_rfl⟩
  have hloop (e : E) (he : g.coupling e ≠ J e) : G.charge e = 1 := by
    have ht : g.left e ∈ B ∧ g.right e ∈ B := by
      by_contra hn
      exact he (ite_eq_right hn).symm
    simp [G,Bridge.Graph.charge,identify,oneRoot,ht.1,ht.2]
  have same (e : E) (he : ¬ (g.left e ∈ B ∧ g.right e ∈ B)) : G.charge e = H.charge e := by
    have hw (v) (h : v ∈ B → v ∈ T) : oneRoot B v = oneRoot T v := by
      simp only [oneRoot,show v ∈ B ↔ v ∈ T from ⟨h,fun h' => hs h'⟩]
    exact congrArg₂ (· / ·)
      (congrArg XY.evaluation (hw (g.left e) fun h => hl e h fun h' => he ⟨h,h'⟩))
      (congrArg XY.evaluation (hw (g.right e) fun h => hr e h fun h' => he ⟨h',h⟩))
  have ha : XY.angleWeight G.charge J 1 = XY.angleWeight H.charge J 1 := by
    funext z
    rw [XY.angleWeight,XY.angleWeight]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    by_cases h : g.left e ∈ B ∧ g.right e ∈ B
    · rw [show J e = 0 from ite_eq_left h,zero_mul,zero_mul]
    rw [same e h]
  have hx' : x ∉ T := fun hn => hx (hs hn)
  simp only [diagonal,show oneRoot B x = some x from ite_eq_right hx,
    show oneRoot T x = some x from ite_eq_right hx',four_formula,
    Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
  let p := XY.evaluation (none : Option V) * XY.evaluation none /
    (XY.evaluation (some x) * XY.evaluation (some x))
  refine (fourier_loops G.charge hloop p).trans_le (le_trans (le_of_eq ?_)
    (FixedCenter.Four.Word.fourier_mono H.charge (fun e => (hj e).1) (fun e => (hj e).2) p))
  rw [XY.fourier,XY.fourier,XY.coefficient,XY.coefficient,XY.partition,XY.partition,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
