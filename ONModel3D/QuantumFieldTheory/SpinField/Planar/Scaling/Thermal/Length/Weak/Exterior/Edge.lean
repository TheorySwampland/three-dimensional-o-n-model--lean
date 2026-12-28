module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume

/-! Compare one fixed field in nested free volumes. All new physical bonds are restored after extending the small graph by zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian XY
open Thermal.Ring (identify)
open Ring.Patch (inclusion field)
open Current.Twist.Row.Jump (four_formula)

namespace Exterior

variable {V W E D : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype D]

theorem edges (g : Bridge.Graph V E) (G : Bridge.Graph W D)
    (ι : V → W) (κ : E ↪ D)
    (hl : ∀ e, G.left (κ e) = ι (g.left e)) (hr : ∀ e, G.right (κ e) = ι (g.right e))
    (hJ : ∀ e, g.coupling e ≤ G.coupling (κ e)) (p : Charge V) (q : Charge W)
    (he : ∀ θ, p (θ ∘ ι) = q θ) :
    XY.fourier g.charge g.coupling p ≤ XY.fourier G.charge G.coupling q := by
  refine (project g ι p q he).trans ?_
  let J := Function.extend κ g.coupling (0 : D → ℝ)
  have hj (e : E) : J (κ e) = g.coupling e := κ.injective.extend_apply _ _ e
  have hz (f) (hf : f ∉ Set.range κ) : J f = 0 := Function.extend_apply' _ _ f hf
  have hb (f : D) : 0 ≤ J f ∧ J f ≤ G.coupling f := by
    by_cases hf : f ∈ Set.range κ
    · obtain ⟨e, rfl⟩ := hf
      rw [hj]
      exact ⟨g.nonneg e, hJ e⟩
    rw [hz _ hf]
    exact ⟨le_rfl, G.nonneg _⟩
  have hw (z : W → Circle) : XY.angleWeight (identify g ι).charge g.coupling 1 z =
      XY.angleWeight G.charge J 1 z := by
    unfold XY.angleWeight
    refine congrArg Real.exp <| Fintype.sum_of_injective κ κ.injective _ _ ?_ ?_
    · intro f hf
      rw [hz f hf, zero_mul]
    · intro e
      rw [hj]
      have hx : G.charge (κ e) z = (identify g ι).charge e z := by
        change z (G.left (κ e)) / z (G.right (κ e)) = _
        rw [hl,hr]
        rfl
      rw [hx,Pi.one_apply,Pi.one_apply]
  refine le_trans (le_of_eq ?_) (FixedCenter.Four.Word.fourier_mono G.charge
    (fun f => (hb f).1) (fun f => (hb f).2) q)
  rw [XY.fourier,XY.fourier,XY.coefficient,XY.coefficient,XY.partition,XY.partition]
  simp only [hw]

variable {β t : ℝ} {Λ Ω : Finset Site}

theorem ratio_mono (hβ : 0 ≤ β) (hΛ : Λ ⊆ Ω) (S : Finset ↥Λ) (x v : ↥Λ) (ht : 0 ≤ t) :
    let ι := inclusion hΛ
    ratio (Bridge.freeGraph hβ Λ) S x v t ≤
      ratio (Bridge.freeGraph hβ Ω) (S.map ι) (ι x) (ι v) t := by
  intro ι
  rw [ratio_eq _ _ _ _ ht,ratio_eq _ _ _ _ ht]
  simp only [four_formula,Bridge.Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
  let κ := inclusion (XY.Current.internal_mono hΛ)
  refine edges _ _ (Option.map ι) (κ.sumMap ι) ?_ ?_ ?_ _ _ (fun _ => rfl)
  · rintro (e|j) <;> rfl
  · rintro (e|j) <;> rfl
  · rintro (e|j)
    · exact le_rfl
    · change field S t j ≤ field (S.map ι) t (ι j)
      by_cases h : j ∈ S
      · rw [Ring.Patch.field,Ring.Patch.field,ite_eq_left h,
          ite_eq_left (Finset.mem_map_of_mem ι h)]
      rw [Ring.Patch.field,ite_eq_right h]
      exact ite_nonneg ht le_rfl

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
