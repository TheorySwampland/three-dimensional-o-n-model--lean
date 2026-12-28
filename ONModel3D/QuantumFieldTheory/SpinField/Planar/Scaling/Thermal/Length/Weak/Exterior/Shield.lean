module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Edge

/-! An identification can be enlarged under a graph embedding. Once all exterior sites are wired, deleting the resulting loops leaves only their inner boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics PhaseDiagram NonGaussian Arrival
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open Ring.Lattice.Certificate (fourier_loops)
open Current.Twist.Row.Jump (four_formula)

namespace Exterior

variable {V W E D : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Fintype E] [Fintype D] (g : Bridge.Graph V E)

theorem enlarge (G : Bridge.Graph W D) (ι : V → W) (κ : E ↪ D)
    (hl : ∀ e, G.left (κ e) = ι (g.left e)) (hr : ∀ e, G.right (κ e) = ι (g.right e))
    (hJ : ∀ e, g.coupling e ≤ G.coupling (κ e)) {S : Finset V} {T : Finset W}
    (hs : ∀ i ∈ S, ι i ∈ T) (x v w : V) :
    four (identify g (oneRoot S)) (oneRoot S v) (oneRoot S w) (oneRoot S x) (oneRoot S x) 1 ≤
      four (identify G (oneRoot T)) (oneRoot T (ι v)) (oneRoot T (ι w))
        (oneRoot T (ι x)) (oneRoot T (ι x)) 1 := by
  let π (j : Option V) := j.bind (oneRoot T ∘ ι)
  have hπ (i : V) : π (oneRoot S i) = oneRoot T (ι i) := by
    by_cases hi : i ∈ S
    · simp [π,oneRoot,hi,hs i hi]
    · simp [π,oneRoot,hi]
  simp only [four_formula,Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
  refine edges (identify g (oneRoot S)) (identify G (oneRoot T)) π κ
    (fun e => ?_) (fun e => ?_) hJ _ _ ?_
  · simp only [identify,Function.comp_apply,hl,hπ]
  · simp only [identify,Function.comp_apply,hr,hπ]
  intro z
  change z (π (oneRoot S v)) * z (π (oneRoot S w)) /
    (z (π (oneRoot S x)) * z (π (oneRoot S x))) = _
  simp only [hπ]
  rfl

theorem shrink {B T : Finset V} (hT : T ⊆ B)
    (hl : ∀ e, g.left e ∈ B → g.right e ∉ B → g.left e ∈ T)
    (hr : ∀ e, g.right e ∈ B → g.left e ∉ B → g.right e ∈ T)
    (x v w : V) :
    four (identify g (oneRoot B)) (some v) (some w) (some x) (some x) 1 ≤
      four (identify g (oneRoot T)) (some v) (some w) (some x) (some x) 1 := by
  let G := identify g (oneRoot B)
  let H := identify g (oneRoot T)
  let J (e : E) := if g.left e ∈ B ∧ g.right e ∈ B then 0 else g.coupling e
  have hj (e : E) : 0 ≤ J e ∧ J e ≤ g.coupling e := by
    unfold J
    split
    · exact ⟨le_rfl,g.nonneg e⟩
    · exact ⟨g.nonneg e,le_rfl⟩
  have hloop (e : E) (he : g.coupling e ≠ J e) : G.charge e = 1 := by
    by_cases h : g.left e ∈ B ∧ g.right e ∈ B
    · simp [G,Bridge.Graph.charge,identify,oneRoot,h.1,h.2]
    · exact (he (ite_eq_right h).symm).elim
  have ha (z) : XY.angleWeight G.charge J 1 z = XY.angleWeight H.charge J 1 z := by
    rw [XY.angleWeight,XY.angleWeight]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    by_cases h : g.left e ∈ B ∧ g.right e ∈ B
    · rw [show J e = 0 from ite_eq_left h,zero_mul,zero_mul]
    have he : G.charge e = H.charge e := by
      by_cases h₁ : g.left e ∈ B
      · have h₂ : g.right e ∉ B := fun hx => h ⟨h₁,hx⟩
        simp [G,H,Bridge.Graph.charge,identify,oneRoot,h₁,h₂,hl e h₁ h₂,
          show g.right e ∉ T from fun h' => h₂ (hT h')]
      have hn : g.left e ∉ T := fun h' => h₁ (hT h')
      by_cases h₂ : g.right e ∈ B
      · simp [G,H,Bridge.Graph.charge,identify,oneRoot,h₁,hn,h₂,hr e h₂ h₁]
      simp [G,H,Bridge.Graph.charge,identify,oneRoot,h₁,hn,h₂,
        show g.right e ∉ T from fun h' => h₂ (hT h')]
    rw [he]
  simp only [four_formula,Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
  let p := XY.evaluation (some v) * XY.evaluation (some w) /
    (XY.evaluation (some x) * XY.evaluation (some x))
  refine (fourier_loops G.charge hloop p).trans_le (le_trans (le_of_eq ?_)
    (FixedCenter.Four.Word.fourier_mono H.charge (fun e => (hj e).1) (fun e => (hj e).2) p))
  rw [XY.fourier,XY.fourier,XY.coefficient,XY.coefficient,XY.partition,XY.partition]
  simp only [ha]

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
