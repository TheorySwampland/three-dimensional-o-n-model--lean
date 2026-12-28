module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume

/-! A comparison for an arbitrary transported angular reading.
The embedded free graph and the periodic graph use the very same
edge labels, with zero strength on all unused edges before applying
ferromagnetic comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Torus

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open StatisticalMechanics NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open NonGaussian.Bridge.Chain.Signed (environment)
open Arrival (four)
open Region (vertex bond graph place place_mem)

theorem embed_charge {I E V D : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype D]
    (g : Bridge.Graph I E) (G : Bridge.Graph V D) (ι : I ↪ V) (κ : E ↪ D)
    (hl : ∀ e, G.left (κ e) = ι (g.left e)) (hr : ∀ e, G.right (κ e) = ι (g.right e))
    (hJ : ∀ e, g.coupling e ≤ G.coupling (κ e))
    (p : XY.Charge I) (r : XY.Charge V) (he : ∀ z : V → Circle, p (z ∘ ι) = r z) :
    XY.fourier g.charge g.coupling p ≤ XY.fourier G.charge G.coupling r := by
  let J := Function.extend κ g.coupling (0 : D → ℝ)
  have hj (e : E) : J (κ e) = g.coupling e := κ.injective.extend_apply _ _ e
  have hz (f) (hf : f ∉ Set.range κ) : J f = 0 := Function.extend_apply' _ _ f hf
  have hb (f : D) : 0 ≤ J f ∧ J f ≤ G.coupling f := by
    by_cases hf : f ∈ Set.range κ
    · obtain ⟨e,rfl⟩ := hf
      rw [hj]
      exact ⟨g.nonneg e,hJ e⟩
    rw [hz _ hf]
    exact ⟨le_rfl,G.nonneg _⟩
  have hw (z : V → Circle) : XY.angleWeight g.charge g.coupling 1 (z ∘ ι) =
      XY.angleWeight G.charge J 1 z := by
    unfold XY.angleWeight
    refine congrArg Real.exp <| Fintype.sum_of_injective κ κ.injective _ _ ?_ ?_
    · intro f hf
      rw [hz f hf, zero_mul]
    · intro e
      have h : G.charge (κ e) z = g.charge e (z ∘ ι) := by
        change z (G.left (κ e)) / z (G.right (κ e)) = _
        rw [hl,hr]
        rfl
      rw [hj,h,Pi.one_apply,Pi.one_apply]
  have ht (z : V → Circle) : XY.realTest p 1 (z ∘ ι) = XY.realTest r 1 z := by
    simp only [XY.realTest, ContinuousMap.coe_mk, he]
  rw [XY.fourier_eq, XY.fourier_eq]
  refine le_trans (le_of_eq ?_) (XY.comparison G.charge (fun f => (hb f).1)
    (fun f => (hb f).2) 1 _ 1)
  have hW := XY.continuous_angleWeight g.charge g.coupling 1
  rw [XY.angleAverage, XY.angleAverage, XY.partition, XY.partition,
    ← Ring.Patch.integral_restrict ι ((XY.realTest p 1).continuous.fun_mul hW),
    ← Ring.Patch.integral_restrict ι hW]
  simp only [hw,ht]

theorem embed_four {P : Side} {m : ℕ} {z : Cube P} {q : Cube P → ℝ}
    (hm : 2*m < P.val) (hq : Fresh (ball m z) q) (a b i : ↥(box m)) :
    four (freeGraph NonGaussian.Threshold.betaChi_pos.le (box m)) a b i i 1 ≤
      four (Region.graph P) (place z a.val) (place z b.val) (place z i.val) (place z i.val) q := by
  let g := freeGraph NonGaussian.Threshold.betaChi_pos.le (box m)
  let ι := vertex hm z
  let κ := Region.bond hm z
  have hl (e) : (Region.graph P).left (κ e) = ι (g.left e) := rfl
  have hr (e) : (Region.graph P).right (κ e) = ι (g.right e) := by
    change place z e.val.1 + project P (Pi.single e.val.2 1) =
      place z (e.val.1 + Pi.single e.val.2 1)
    rw [place,place,map_add,add_right_comm]
  have hu (x : ↥(box m)) : q (ι x) = 1 := hq.2.2 _ (place_mem hm z x.property)
  have hw (e) : g.coupling e ≤ (environment (Region.graph P) q).coupling (κ e) := by
    change g.coupling e ≤ (Region.graph P).weaken q (κ e)
    rw [Bridge.Graph.weaken,hl,hr,hu,hu,Real.sqrt_one,mul_one,mul_one]
    exact le_rfl
  change four g a b i i 1 ≤ four (Region.graph P) (ι a) (ι b) (ι i) (ι i) q
  simp only [Jump.four_formula, Pi.one_apply, hu, Real.sqrt_one, one_mul,
    Bridge.Graph.weaken_one]
  exact embed_charge g (environment (Region.graph P) q) ι κ hl hr hw _ _ (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Torus
end
