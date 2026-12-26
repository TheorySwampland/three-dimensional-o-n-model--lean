module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ward
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound

/-! The marked moment is nonnegative on each angular fiber. Its sum
against the applied field is the second harmonic on the marked site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open LeeYang PhaseDiagram Moderate.Compare
open Large.Plane (energy triple continuous_bracket mean_bracket place_first place_second
  bracket_const_mul)
open LayerBridge.Capacity (mean_const_mul)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}

theorem continuous_triple (u v : E → I) (i j : I) :
    Continuous fun σ : I → Spin N => triple a b u v J g σ i i j :=
  (((continuous_radius_at i).mul (continuous_radius_at i)).mul (continuous_radius_at j)).mul
    (continuous_bracket (F := fun _ x => XY.re (x i) * XY.im (x i) * XY.im (x j))
      (((continuous_re_at i).mul (continuous_im_at i)).mul (continuous_im_at j)))

variable (h : Easy hab J g U) (u v : E → I)
include h

theorem mean_triple (i j : I) :
    mean (energy a u v J g U) (fun σ => triple a b u v J g σ i i j) =
      Sign.triple (mean (energy a u v J g U)) a b i j := by
  rw [Sign.triple, ← mean_bracket hab h.visible h.continuous
    (F := fun σ => (σ i).val a * (σ i).val b * (σ j).val b)
    (((continuous_coord i a).mul (continuous_coord i b)).mul (continuous_coord j b))]
  refine congrArg (mean _) (funext fun σ => ?_)
  simp only [place_first, place_second, triple]
  rw [← bracket_const_mul]
  exact congrArg _ (funext fun x => by ring)

theorem triple_nonneg (i j : I) :
    0 ≤ Sign.triple (mean (energy a u v J g U)) a b i j := by
  rw [← mean_triple h]
  exact Moderate.Record.mean_nonneg fun σ => Large.Plane.triple_nonneg h.bond h.field σ i i j

theorem triple_sum (i : I) :
    ∑ j, g j * Sign.triple (mean (energy a u v J g U)) a b i j =
      Column.same (mean (energy a u v J g U)) a b i i := by
  rw [Column.same, ← mean_split h, ← funext fun σ => Large.Plane.sum_triple (a := a)
    (b := b) (u := u) (v := v) (J := J) (h := g) (σ := σ) i i]
  rw [mean_sum (h.continuous_energy u v) (F := fun j σ => g j * triple a b u v J g σ i i j)
    _ fun j _ => continuous_const.mul (continuous_triple u v i j)]
  simp only [mean_const_mul, mean_triple h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
