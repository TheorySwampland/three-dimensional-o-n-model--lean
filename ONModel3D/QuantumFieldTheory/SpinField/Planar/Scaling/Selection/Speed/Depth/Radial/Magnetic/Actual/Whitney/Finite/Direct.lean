module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise perturbation estimate at any positive scale, including rare conditional laws with very large moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {p q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w : ℝ}

theorem direct (hw : 0 < w) (hd : d ≤ I) (hI : 0 < I)
    (hH : Moment q I w H) (hV : ∀ x, |V x| ≤ w) (hf : ∀ x, |f x| ≤ 1)
    (h₀ : Accurate p q H V 1 d w) (h₁ : Accurate p q H V f d w) :
    |read d (response p V f) - read d (response q (H+V) f)| ≤ price d * w^d := by
  have h4 : w ≤ 4*w := by linarith only [hw]
  have hp := (Moment.uniform p I hw.le hV).mono h4
  have hq := hH.mono h4
  have hm : Moment q I (4*w) (H+V) := by
    rw [show 4*w = 2*(w+w) by ring]
    exact hH.add (Moment.uniform q I hw.le hV) hI
  have hu := normalizer_bound hp hw hd
  have hₚ := bounded hp hw hd hf
  have hᵣ := bounded hm hw hd hf
  refine unscale (u := read d (partition p V)) hw (hₚ.evaluate hw.le) (hᵣ.evaluate hw.le) ?_
  intro hl
  have hv : w ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (limit_one d) hw.le
    linarith only [h,hl,hw]
  exact ⟨hu.near hw.le hv (Meet.Taylor.partition_unit p V),
    combine (original hp hw hv hd hf) (comparison hq hw hv hd hV hf h₁)
      (corrected hq hm hw hv hd hV hf) (comparison hq hw hv hd hV (fun _ => by simp) h₀)
      (hᵣ.small hw.le hv)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
