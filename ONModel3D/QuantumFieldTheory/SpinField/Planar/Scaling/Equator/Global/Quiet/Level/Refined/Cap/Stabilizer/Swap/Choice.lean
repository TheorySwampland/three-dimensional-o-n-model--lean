module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Put both exact radii in one admissible pair. The common belt has relative width at most one per thousand on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Loop.Time
open Refined.Cell (Dilates InteriorExact ExteriorExact chartRadius envelope)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {c : ℂ} {R b i o u s : ℝ}

local notation "P" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

structure Narrow (b i o : ℝ) : Prop where
  positive : 0 < b
  small : b < 2
  lower : i < b
  upper : b < o
  left : 999/1000*b < i
  right : o < 1001/1000*b
  product : i*o = b^2

theorem symmetric (hb : 0 < b) (hl : b < 2) (ho : o ∈ Ioo b (1001/1000*b)) :
    Narrow b (b^2/o) o := by
  have hp := hb.trans ho.1
  refine ⟨hb,hl,inner hb ho.1,ho.1,?_,ho.2,div_mul_cancel₀ _ hp.ne'⟩
  rw [lt_div_iff₀ hp]
  linarith only [mul_lt_mul_of_pos_left ho.2 hb,sq_pos_of_pos hb]

namespace Narrow

variable (h : Narrow b i o)
include h

theorem inside : 0 < i := by linarith only [h.positive,h.left]

theorem outside : 0 < o := h.positive.trans h.upper

theorem margins : b-i ∈ Ioo (32*((o-b)/48)) (64*((o-b)/48)) := by
  have he : (b-i)*o = (o-b)*b := by linarith only [h.product]
  have hv : (o-b)*b < (o-b)*o := mul_lt_mul_of_pos_left h.upper (sub_pos.mpr h.upper)
  have ht : (o-b)*o < (o-b)*(3/2*b) := mul_lt_mul_of_pos_left
    (by linarith only [h.right,h.positive]) (sub_pos.mpr h.upper)
  constructor <;> apply lt_of_mul_lt_mul_right _ h.outside.le <;> linarith only [ht,hv,he]

theorem pair (hs : 0 < s) (hd : Dilates G) (ht : Target W u c b)
    (hg : Radius.Selected P 0 c (chartRadius u) b i o) :
    Pair W u c b ((o-b)/48) i o :=
  ⟨ht,div_pos (sub_pos.mpr h.upper) (by norm_num),
    by linarith only [h.right,h.small],hg.placed hd hs,h.margins,
    ⟨by linarith only [h.upper],by linarith only [h.upper]⟩⟩

end Narrow

theorem choose [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hd : Dilates G) (hs : 0 < s) (ht : Target W u c b) :
    ∃ i o δ, Narrow b i o ∧ Pair W u c b δ i o := by
  have hl : b < 2 := by linarith only [ht.room,dist_nonneg (x := c) (y := 0)]
  obtain ⟨o,ho,hc⟩ := selected (c := c) (R := chartRadius u) q hd ht.positive
    (by linarith only [Cell.chart_large ht.ratio,ht.room,hl])
  have hh := symmetric ht.positive hl ho
  exact ⟨_,_,_,hh,hh.pair hs hd ht hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
