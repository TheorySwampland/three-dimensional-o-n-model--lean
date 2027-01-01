module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph
import Mathlib.Tactic.Ring

/-! Sum over the reverse degree before discarding the tracking register. The full support power stays attached even at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ : ℝ} {U X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (hη : η.val < b.val) (hb : b.val < θ.val)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


theorem evaluated {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    (π : Ω → V) (hπ : Measurable π) {x : ℕ → N Ω} {n : ℕ}
    {T : Reading Ω} {a : Wide} {α : ℂ} {f : Table.Map V}
    (ho : ∀ j < n, x j = 0) (hs : Summable fun j => ‖t^j • x j‖)
    (he : ∀ j, continuation T a (x j) t = α * ↑(N.eval _ (N.reindex π hπ (x j)) f)) :
    (t:ℂ)^n * divided T a x n t =
      α * ↑(N.eval _ (N.reindex π hπ (∑' j, t^j • x j)) f) := by
  let L := ((N.eval _).flip f).comp (N.reindex π hπ)
  let u := fun j => α * (L (t^j • x j) : ℂ)
  have hh : HasSum u (α * ↑(N.eval _ (N.reindex π hπ (∑' j, t^j • x j)) f)) :=
    (Complex.hasSum_ofReal.mpr (hs.of_norm.hasSum.mapL L)).mul_left α
  have hz : ∑ j ∈ range n, u j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp only [u,ho _ (mem_range.mp hj),smul_zero,map_zero,Complex.ofReal_zero,mul_zero]
  rw [← hh.tsum_eq,← hh.summable.sum_add_tsum_nat_add n,hz,zero_add,divided,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [he,Nat.add_comm j n]
  change _ = α * (L (t^(n+j) • x (n+j)) : ℂ)
  rw [map_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
  change _ = α * ((t:ℂ)^n * (t:ℂ)^j * (N.eval _ (N.reindex π hπ (x (n+j))) f : ℂ))
  ring

omit [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Fintype Z] in
theorem row_coefficient (a : Wide) (x : N (State I Z F u r Z₀.zone)) (t : ℝ) :
    continuation (signal Z₀ R) a x t =
      continuation R a (N.reindex forget measurable_forget x) t := by
  simp only [continuation,signal,N.eval_reindex]

theorem graph_evaluation (hu : U ⊆ Z₀.zone) {f : Table.Map (Label.State I Z F u r Z₀.zone)}
    {α : ℂ} (hs : Summable fun j => ‖t^j • row Z₀ b₀ z P hη hb U t X j‖)
    (he : ∀ j, let y := N.reindex forget measurable_forget (row Z₀ b₀ z P hη hb U t X j)
      continuation R b y t = α * ↑(N.eval _ y f)) :
    (t:ℂ)^X.card * trialRead Z₀ b₀ z P R hη hb U t X =
      α * ↑(N.eval _ (unmarkedGraph Z₀ b₀ z P hη hb U t X) f) := by
  refine evaluated forget measurable_forget (T := signal Z₀ R) (a := b)
    (fun _ hj => row_order Z₀ b₀ z P hη hb hu t hj) hs ?_
  exact fun j => (row_coefficient Z₀ R b _ t).trans (he j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
