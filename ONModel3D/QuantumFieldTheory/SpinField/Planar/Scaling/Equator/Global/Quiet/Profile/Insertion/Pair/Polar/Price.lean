module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local price and exact zero mean of the odd ring. Multiplication
by a coordinate and summation over sites give four powers of the
physical radius, before any polar transfer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical NonGaussian MeasureTheory Real Set Stress.Fixed Stress.Fixed.Construction
open Rigid.Special.WallFilter (Scalar Polar Reading m)
open Rigid.Special.Source.Flux (layer_support layer_price)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Thermal.Exclusion.Wall.Prediction (pin)

variable {F : Frame} {n : ℕ} {r : ℝ} {w : Site → ℝ}

theorem vectorLayer_reading (hν : IsFreeBoundaryState betaChi F.ν)
    (hn : 1 ≤ n) (hx : IsBoundedObservable F.A)
    (hs : DependsOn F.A (box n : Set Site)) (hp : Polar (F.vectorLayer n w))
    (i : Fin 3) : Reading F.ν ((4096*n:ℕ):ℝ) (F.vectorLayer n w i) := by
  have hb := vectorLayer_bounded hx n w i
  refine ⟨hb,?_,?_⟩
  · rw [Nat.floor_natCast]
    intro σ τ e
    exact congrArg₂ (· * ·) (layer_support hn hs (F.ringMoment w i) e)
      (dependsOn_box_mono (by omega : n ≤ 4096*n) hs e)
  have he : signedPermutation (Equiv.refl _) (Stress.direction ∘ fun _ => false) = Neg.neg := by
    funext x j
    simp [signedPermutation, Stress.direction]
  have hi := integral_signedPermutation (Threshold.reflected hν).1.cubic
    (Equiv.refl _) (fun _ => false) hb.1
  simp only [he,hp.odd,integral_neg] at hi
  exact neg_eq_self.mp hi

theorem vectorLayer_price : ∃ K > (0:ℝ), ∀ {F : Frame} {r : ℝ} {w : Site → ℝ},
    F.Radial r w → 0 < r → 128 ≤ r*exp F.t →
    IsBoundedObservable F.A → DependsOn F.A (box (Count.inner (exp F.t) r) : Set Site) →
    let n := Count.inner (exp F.t) r
    m (2*((4096*n:ℕ):ℝ)) (F.vectorLayer n w) ≤
      K * (r^4 * (prediction F.A n)^2) := by
  obtain ⟨C,hC,hc⟩ := pin Current.bounded_twist
  have := Count.volumeCost_pos
  refine ⟨3*C^2*Count.volumeCost*2,by positivity,?_⟩
  intro F r w h hr hu hx hs n
  have hn : 1 ≤ n := (Count.inner_bounds hu).1
  have hl : 4096*n ≤ ⌊2*((4096*n:ℕ):ℝ)⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_left (by positivity) (by norm_num))
  let A := C^2 * (Count.volumeCost * r^3 * (2*r) * prediction F.A n) * prediction F.A n
  have ht (i : Fin 3) : prediction (F.vectorLayer n w i) ⌊2*((4096*n:ℕ):ℝ)⌋₊ ≤ A :=
    (layer_price hC hc hn hl hx hx hs hs (F.ringMoment w i)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Count.charge_le (exp_pos F.t) hu (by positivity : 0 ≤ 2*r)
          (fun z _ => h.moment_le hr i z) F.A) (sq_nonneg _)) (prediction_nonneg ..))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  unfold A
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
