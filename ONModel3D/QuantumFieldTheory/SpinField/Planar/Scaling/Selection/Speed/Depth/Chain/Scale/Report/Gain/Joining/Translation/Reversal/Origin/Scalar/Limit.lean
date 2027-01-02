module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar.Compare

/-! Fixed parent events require the child comparison on one fixed window. The channel is unchanged while the physical trial and both board readings vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar

open Finset Filter Reference MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Network Network.Flow
open Joining.Precision (response)
open Joining.Precision.Chart (valuation represents exposed)
open Translation.Interior.Pin (estimate)
open Normalize (total)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m M N : ℕ}
    (K : Word B m → Law B) (p : Word B M)

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {u r H δ t : ℝ} {n : ℕ}

set_option maxHeartbeats 1200000

variable (T : ℕ → Tilt (Word B m)) (S : ℕ → ℂ → Finset Site → ℂ)
    (R : ℕ → Word (Word B m) M → ℂ → Finset Site → ℂ)
    (C : ℕ → Course F B m n u r H δ)
    {a : ℕ → ℕ}
    (O : ∀ j, ContinuousMultilinearMap ℝ (fun _ : ↥(box (a j)) => E) ℝ)
    (U : ∀ j, ↥(box (a j)) → Word B m → E)
    (G : ∀ j, ↥(box (a j)) → B → E)

theorem limit_iff (h : ∀ᶠ j in atTop, box M ⊆ box (a j))
    (hv : ∀ᶠ j in atTop, box M ⊆ (T j).zone)
    (hp : ∀ᶠ j in atTop, Positive (T j) t)
    (hr : ∀ᶠ j in atTop, represents (O j) K (U j)
      (fun i => Joining.Precision.Chart.price (T j) t i.val) (G j))
    (hu : ∀ᶠ j in atTop, ∀ x, O j (fun i => U j i (x i)) = exposed (T j) t (box (a j)) x)
    (hf : ∀ q, Tendsto (fun j => (Translation.Interior.Pin.gap (T j) (S j) (R j) q t).re) atTop (𝓝 0)) :
    Tendsto (fun j => pinError (C j) (O j) (G j) M p) atTop (𝓝 0) ↔
      Tendsto (fun j => residual (N := a j) K p (T j) (S j) (R j) (C j) t) atTop (𝓝 0) := by
  have hf' : Tendsto (fun j => ∑ q, conditional K p q *
      (Translation.Interior.Pin.gap (T j) (S j) (R j) q t).re) atTop (𝓝 0) := by
    simpa only [mul_zero,sum_const_zero] using
      tendsto_finsetSum univ fun q _ => (hf q).const_mul (conditional K p q)
  constructor
  · intro hx
    have h₀ := hx.sub hf'
    rw [sub_zero] at h₀
    refine h₀.congr' ?_
    filter_upwards [h,hv,hp,hr,hu] with j hj hjv hjp hjr hju
    rw [compare K p (T j) (S j) (R j) (C j) (O j) (U j) (G j) hj hjv hjp hjr hju,
      add_sub_cancel_left]
  intro hx
  have h₀ := hf'.add hx
  rw [zero_add] at h₀
  refine h₀.congr' ?_
  filter_upwards [h,hv,hp,hr,hu] with j hj hjv hjp hjr hju
  exact (compare K p (T j) (S j) (R j) (C j) (O j) (U j) (G j) hj hjv hjp hjr hju).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar
end
