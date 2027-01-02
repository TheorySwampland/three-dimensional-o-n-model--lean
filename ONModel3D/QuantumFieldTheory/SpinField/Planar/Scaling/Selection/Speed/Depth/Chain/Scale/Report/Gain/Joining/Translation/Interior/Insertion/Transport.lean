module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Tensor
import Mathlib.Tactic.Ring

/-! Sum the activated row in its original space and only then transport it to the observed chart. The equality is valid at zero, with the full support degree attached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion

open Finset Filter Network Network.Flow MeasureTheory
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (tensor)
open scoped Classical Topology

variable {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {T : Reading W} {θ : Wide} {m n : ℕ} {t : ℝ} {l : Filter ℝ}

set_option maxHeartbeats 800000

theorem transport (A : N U →L[ℝ] N W) {x : ℕ → N U} {f : Table.Map W}
    (ho : ∀ j < m, x j = 0) (hs : Summable fun j => ‖t^j • x j‖)
    (he : ∀ j, continuation T θ (A (x j)) t = ↑(N.eval _ (A (x j)) f)) :
    (t:ℂ)^m * divided T θ (fun j => A (x j)) m t =
      ↑(N.eval _ (A (∑' j, t^j • x j)) f) := by
  let L := ((N.eval _).flip f).comp A
  let u := fun j => (L (t^j • x j) : ℂ)
  have hh : HasSum u (N.eval _ (A (∑' j, t^j • x j)) f : ℂ) :=
    Complex.hasSum_ofReal.mpr (hs.of_norm.hasSum.mapL L)
  have hz : ∑ j ∈ range m, u j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp only [u,ho _ (mem_range.mp hj),smul_zero,map_zero,Complex.ofReal_zero]
  rw [← hh.tsum_eq,← hh.summable.sum_add_tsum_nat_add m,hz,zero_add,divided,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [he,Nat.add_comm j m]
  change _ = (L (t^(m+j) • x (m+j)) : ℂ)
  rw [map_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
  change _ = (t:ℂ)^m * (t:ℂ)^j * (N.eval _ (A (x (m+j))) f : ℂ)
  ring

theorem pushed {x : ℕ → N U} {f : Table.Map W}
    {ψ : U × V → W} {β : U × V → ℝ}
    (hψ : Measurable ψ) (hβ : Measurable β) (h₁ : ∀ z, |β z| ≤ 1)
    (v : N V)
    (ho : ∀ j < m, x j = 0) (hs : Summable fun j => ‖t^j • x j‖)
    (he : ∀ y : N W, continuation T θ y t = ↑(N.eval _ y f)) :
    (t:ℂ)^m * divided T θ (fun j => N.push ψ β hψ hβ zero_le_one h₁
      (N.product (x j) v)) m t =
      ↑(N.eval _ (N.product (∑' j, t^j • x j) v) (N.pull ψ β hψ hβ zero_le_one h₁ f)) :=
  by
    let A := (N.push ψ β hψ hβ zero_le_one h₁).comp (N.product.flip v)
    have h := transport A (T := T) (θ := θ) (f := f) ho hs (fun _ => he _)
    simp only [A,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,N.eval_push] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
