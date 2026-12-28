module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Calibration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore the whole panel after a wall substitution. The expense
is proportional to the information remaining at the target, up to a
small exponent loss and an arbitrary inverse power of the ratio.
All constants are chosen before the finite volume or the history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Plan.Fisher (panel_tags site_mem)

variable {ν : Ramp.Channel.State} {ε E C γ K : ℝ} {n k : ℕ}

theorem of_pointwise (hν : IsFreeBoundaryState betaChi ν)
    (hk : (k:ℝ) ≤ ε*n) (hK : 0 < K) (hm : Pointwise ν (n+1) K) :
    Bound ν ε k (4*(1+K)) := by
  intro R Λ U P J D A X Z N J₀ σ Y μ hμ hu hj hp hd ha hx hz hn hJ ht hy hv he hc hs hw hq
  let B := 4*(1+K) * (boxSum ν R / ((R:ℝ)+1)^3) * (N^ε * J₀ + 1/N^k)
  have hr := (hμ U (Subset.refl _)).window
  have h₁ : Disjoint D Y.read.toRight :=
    disjoint_left.mpr fun j hj' hy' => he j hj' (site_mem hy')
  refine le_trans (panel_flow (X := X) hr hj hp hd ha Y hy.1 h₁
    (B := Z/X * B) ?_) ?_
  · intro v h i
    refine rate Y hr hj hp hd ha hx hy he h.1 i ?_
    let W : Panel := ⟨Y.support,fun x => v * Y.weight x⟩
    have hW : W.Fits U Z := by
      refine ⟨hy.1,fun x h' => ?_⟩
      have h₀ := hy.2 x h'
      exact ⟨mul_nonneg h.1 h₀.1,(mul_le_of_le_one_left h₀.1 h.2).trans h₀.2⟩
    have hh : Limited (D ∪ W.read.toRight) (Z+Z) := by
      rw [panel_tags]
      exact hv.union (tags_limited hz hW)
    have hd' (j) (hj' : j ∈ D ∪ W.read.toRight) : j.1 ∈ U :=
      (mem_union.mp hj').elim (hd j) fun hy' => hW.1 (site_mem hy')
    exact one_point hν hk hK hm σ i.1.val i.2 hμ hu hj hp hd' ha hx hn hJ ht hh
      (hc _ i.1.property) (hs _ i.1.property) (hw _ i.1.property) (hq v h _ i.1.property)
  exact le_of_eq (by unfold B; ring)

theorem finite (a : Calibration ν E C γ) (hε : 0 < ε) (k : ℕ) :
    ∃ F : ℝ, 0 < F ∧ Bound ν ε k F := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/ε)
  have hk := (div_le_iff₀' hε).mp hn.le
  obtain ⟨K,hK,h⟩ := pointwise (Nat.succ_pos n) (High.bound a 1 zero_le_one (Nat.succ_pos n))
  exact ⟨4*(1+K),by positivity,of_pointwise a.free hk hK h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
