module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Unique
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Complete moment recovery at fixed positive dose. A comparison
on distinct sites suffices to determine the entire heated law, without
any assertion that the scaled mass on the second sequence vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Collision (State)
open FirstZero.Ball (RealWord integrate)
open FirstZero.Identify (integrable_eval law_eq)
open OrderedPhase.Flat (mixedMoment_component)
open Reheat.Integral (sample tests)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q η : ℝ}
    {u v : ℕ → ℕ} {P Q R : FieldLaw 2} {n : ℕ} {f : Fin n → RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hg : Equator.Rigid.Growth ν η) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (h : HeatedLimit ν S p T q u Q P)

include hν hS hp hg hT hq h

theorem represent (l : Fin n → Fin 2) (hf : ∀ j, HasCompactSupport ⇑(f j)) :
    RealWord P l f = integrate (Equator.Magnetic.kernel P n l) f := by
  let a := mesh u h.pos
  let z := unit ν S p u h.pos
  let b := band T q u
  let F (i : ℕ) (x : Config 2 n) := sample (b i) (a i) (z i) l x * tests (a i) f x
  let G (x : Config 2 n) := Equator.Magnetic.kernel P n l x * ∏ j, f j (x j)
  have ha : Vanishing a := vanishing_reciprocal h.strict h.pos
  have h₀ := Ratio.tendsto_atBot_of_vanishing ha
  have ht : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) atTop (𝓝 (G x)) := by
    filter_upwards [ae_injective_config n] with x hx
    refine ((tracks hS hT hq h hν hp).point n l x hx).mul
      (tendsto_finsetProd Finset.univ fun j _ => ?_)
    exact ((f j).continuous.tendsto (x j)).comp ((Collision.tendsto_rounded _).comp h₀)
  obtain ⟨D,hD,hd⟩ := dominated hν hS hp hg h hf
  have hi := Tendsto.eventually_le_const zero_lt_one ha
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (F i) volume :=
    hi.mono fun i h' => (Reheat.Integral.row hS (b i) h' (z i) l f).1.aestronglyMeasurable
  have he : ∀ᶠ i in atTop, ∀ᵐ x ∂volume, ‖F i x‖ ≤ D x :=
    hd.mono fun _ h' => (ae_injective_config n).mono (h' l)
  have hu := tendsto_integral_filter_of_dominated_convergence D hm he hD ht
  have hv := ((field hS hT hq h).2 n (fun i => componentTest (l i) (f i))).2.2
  exact tendsto_nhds_unique_of_eventuallyEq hv hu
    (hi.mono fun i h' => (Reheat.Integral.row hS (b i) h' (z i) l f).2)

theorem eq (h' : HeatedLimit ν S p T q v Q R) (he : Reheat.Integral.Same P R) : P = R := by
  refine law_eq ?_ (integrable_eval (regular hS hT hq h)) (integrable_eval (regular hS hT hq h'))
  intro F hF n
  suffices mixedMoment P (fun _ : Fin n => F) = mixedMoment R (fun _ : Fin n => F) by
    simpa only [mixedMoment,Fin.prod_const] using this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mixedMoment]
  rcases Nat.even_or_odd n with hev | ho
  · rw [mixedMoment_component (fun _ _ => (h.heated.2 n _).1),
      mixedMoment_component (fun _ _ => (h'.heated.2 n _).1)]
    refine Finset.sum_congr rfl fun l _ => ?_
    let f := fun i => projectTest (l i) F
    have hf : ∀ i, HasCompactSupport ⇑(f i) := fun _ => hasCompactSupport_projectTest hF _
    change RealWord P l f = RealWord R l f
    rw [represent hν hS hp hg hT hq h l hf,represent hν hS hp hg hT hq h' l hf]
    apply integral_congr_ae
    filter_upwards [ae_injective_config n] with x hx
    rw [he n hn hev l x hx]
  rw [Stress.Color.odd_moment (orthogonal hS hT hq h) _ ho,
    Stress.Color.odd_moment (orthogonal hS hT hq h') _ ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
