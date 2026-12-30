module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Insert
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Front
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Placing several priced observations around the central box.
At a larger radius their product costs at most the product of the
prices with one fixed factor for each wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open Filter Set MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel Local distance)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {N r q : ℕ → ℕ} {X Y : ℕ → Observable} {a b s t D M : ℝ}
    {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {x y : H}

open Thermal.Exclusion.Delete.Exterior (Motion time_order)
open Thermal.Exclusion.Detection.Mixing (borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (previous stepped)
open Stress.Fixed (prediction_nonneg)
open Stress.Fixed.Gap.Infinity (product_price)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)

variable {n : ℕ} {B : Fin n → ℝ} {A : ℝ}

theorem group_price (hD : 0 < D) (hc : Motion.WallCost D)
    (hq : ∀ᶠ i in u, 0 < q i) (hA : 0 ≤ A) (hx : Priced ↑u r X A)
    (h : ∀ᶠ i in u, ∃ w : Motion.Front n (r i) (X i), w.inside (q i) ∧
      (∀ k, prediction (w.read k.succ) (w.radius k.succ) ≤ B k) ∧ w.total = Y i) :
    Priced ↑u q Y (D^(n+1)*(A * ∏ k, B k)) := by
  filter_upwards [hq,hx,h] with i hq hx hi
  obtain ⟨w,hw,hb,he⟩ := hi
  rw [← he]
  refine ⟨w.bounded,w.support hw,?_⟩
  have hp := product_price w.apart (fun k => by have := w.steps k; omega) hq hw hD
    (fun k => hc _ (w.steps k)) w.finite w.localize
  rw [Fin.prod_univ_succ,w.near,w.size] at hp
  have hn (k : Fin n) (_ : k ∈ Finset.univ) :=
    prediction_nonneg (w.read k.succ) (w.radius k.succ)
  exact hp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hx.2.2 (Finset.prod_le_prod₀ hn fun k _ => hb k)
      (Finset.prod_nonneg hn) hA) (by positivity))

theorem read_bound (hD : 0 < D) (hc : Motion.WallCost D) (hn : Tendsto N u atTop)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hx : Priced ↑u r X M) (ht : 8*b < t) (hy : Reading C N j X t y) : ‖y‖ ≤ D*M := by
  have h₁ : Tendsto (fun i => ((8*r i:ℕ):ℝ)/N i) u (𝓝 (8*b)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hr.const_mul (8:ℝ)
  have h₂ := radius_limit hn (show 0 < t by linarith)
  refine le_of_tendsto (hy.norm (fun z => j.norm_map z) h₂) ?_
  filter_upwards [hx,(time_order hn h₁ h₂ ht).1,stepped hb (previous hn hb hr)] with i hi hk hs
  rw [borel_norm hi.1 hi.2.1 (by omega)]
  exact (mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi (by omega) hD
    (hc _ (by omega)) hi.1 hi.2.1 hk).trans (mul_le_mul_of_nonneg_left hi.2.2 hD.le)

variable [CompleteSpace H] [CompleteSpace P.E] {J : Conjugation H}
    {l : Flow (UniqueCFT.Geometry.Wedge.Motion H)} {v : ℝ → H}

theorem against_bound (h : Heats J l p) (hv : Backward p v) (g : Planes C N j p)
    (hD : 0 < D) (hc : Motion.WallCost D) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b)) (hM : 0 < M)
    (hx : Priced ↑u r X M) (hbt : 32*b ≤ t) :
    ∃ z, Against C N j v X z ∧ |z| ≤ D*M*‖v t‖ := by
  obtain ⟨y,hy,_⟩ := g.reads hb hr hM hx hbt
  refine ⟨_,backward_pair h hv g hb hr hM hx hbt hy,?_⟩
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (read_bound hD hc g.top hb hr hx (by linarith : 8*b < t) hy)
      (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
