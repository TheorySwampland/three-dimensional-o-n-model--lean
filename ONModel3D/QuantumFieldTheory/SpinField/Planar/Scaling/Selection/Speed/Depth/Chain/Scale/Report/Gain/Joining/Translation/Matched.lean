module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Code
import Mathlib.Tactic.Positivity

/-! A common terminal multilinear program converts local iteration agreement directly into the early history comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Real (log exp)
variable {s K B c : ℝ} {m k n d h : ℕ}

theorem matched {E : Fin n → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {x z : ∀ i, E i} {f : ContinuousMultilinearMap ℝ E ℝ}
    (hs : 0 < s) (hv : s/2 ≤ 1) (hK : 0 ≤ K) (hB : 4*K/(s/2)^k ≤ B)
    (hc : c ≤ log 2/4) (hn : n ≤ d) (hf : ‖f‖ ≤ B * (m+1:ℝ)^d)
    (hm : ∀ i, DualMatch m k s K (x i) (z i)) :
    Term m d B c (f x) (f z) := by
  have hb := (by positivity : 0 ≤ 4*K/(s/2)^k).trans hB
  have he (i) := (hm i).norm hs hv hK hB hc
  exact .matched f x z hn hf
    ((pi_norm_le_iff_of_nonneg hb).mpr fun i => (he i).1)
    ((pi_norm_le_iff_of_nonneg hb).mpr fun i => (he i).2.1)
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (he i).2.2)

theorem program {I : Type} [Fintype I] {a : I → ℕ} {E : ∀ i, Fin (a i) → Type}
    [∀ i j, NormedAddCommGroup (E i j)] [∀ i j, NormedSpace ℝ (E i j)]
    (code : I → Code m d h) (hi : Function.Injective code)
    (f : ∀ i, ContinuousMultilinearMap ℝ (E i) ℝ) (x z : ∀ i j, E i j)
    (hs : 0 < s) (hv : s/2 ≤ 1) (hK : 0 ≤ K) (hB : 4*K/(s/2)^k ≤ B)
    (hc : c ≤ log 2/4) (hn : ∀ i, a i ≤ d) (hf : ∀ i, ‖f i‖ ≤ B * (m+1:ℝ)^d)
    (hm : ∀ i j, DualMatch m k s K (x i j) (z i j)) :
    Early m d h B c (∑ i, f i (x i)) (∑ i, f i (z i)) :=
  .pair code hi _ _ fun i => matched hs hv hK hB hc (hn i) (hf i) (hm i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
