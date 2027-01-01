module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Row
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Assemble the actual responses before differentiating. The incoming price and the change in normalization are common to every outgoing component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {W : Type} [MeasurableSpace W]
    {f : ℕ → N W} {T : ℝ → Table.Map W} {w : W} {t p k A B : ℝ}
    {L V : ℝ → ℝ}

def Answers (f : ℕ → N W) (T : ℝ → Table.Map W) (p k t : ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ᶠ z : ℝ in 𝓝 0, HasSum (fun j => z^j * (p * N.eval _ (f j) (T (t+z)))) (k * L (t+z))

theorem Answers.add {g : ℕ → N W} {M : ℝ → ℝ}
    (h : Answers f T p k t L) (h' : Answers g T p k t M) :
    Answers (fun j => f j + g j) T p k t (fun s => L s + M s) := by
  filter_upwards [h,h'] with z hz hz'
  rw [mul_add]
  refine (hz.add hz').congr_fun fun j => ?_
  simp only [map_add,_root_.add_apply,mul_add]

theorem Answers.sum {ι : Type} {S : Finset ι} {g : ι → ℕ → N W} {M : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, Answers (g i) T p k t (M i)) :
    Answers (fun j => ∑ i ∈ S, g i j) T p k t (fun s => ∑ i ∈ S, M i s) := by
  filter_upwards [(eventually_all_finset S).mpr h] with z hz
  rw [mul_sum]
  refine (hasSum_sum (s := S) hz).congr_fun fun j => ?_
  simp only [map_sum,_root_.sum_apply,mul_sum]

theorem Answers.unprice (h : Answers f T p k t L) (hp : p ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, p * T s w = k * V s)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt V (L s) s) :
    ∀ᶠ z : ℝ in 𝓝 0, HasSum (fun j => z^j * N.eval _ (f j) (T (t+z)))
      (deriv (fun s => T s w) (t+z)) := by
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto 0
  filter_upwards [h,ht.eventually hd,ht.eventually he.eventually_nhds] with z hz hV hE
  have hD : HasDerivAt (fun s => T s w) (p⁻¹ * (k * L (t+z))) (t+z) := by
    refine ((hV.const_mul k).const_mul p⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [hE] with s hs
    exact ((inv_mul_cancel_left₀ hp (T s w)).symm.trans (congrArg (p⁻¹ * ·) hs))
  rw [hD.deriv]
  refine (hz.mul_left p⁻¹).congr_fun fun j => ?_
  rw [mul_left_comm p⁻¹,inv_mul_cancel_left₀ hp]

theorem Answers.velocity (h : Answers f T p k t L) (hp : p ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, p * T s w = k * V s)
    (hd : ∀ᶠ s in 𝓝 t, HasDerivAt V (L s) s)
    (hT : AnalyticAt ℝ T t) (hb : 0 ≤ B)
    (hf : ∀ j, ‖f j‖ ≤ A * B^(j+1)) (m : ℕ) :
    ∑ j ∈ range (m+1), N.eval _ (f j) (coeff t T (m-j)) =
      ((m+1:ℕ):ℝ) * coeff t T (m+1) w :=
  row hT (row_summable hb hf) (h.unprice hp he hd) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
