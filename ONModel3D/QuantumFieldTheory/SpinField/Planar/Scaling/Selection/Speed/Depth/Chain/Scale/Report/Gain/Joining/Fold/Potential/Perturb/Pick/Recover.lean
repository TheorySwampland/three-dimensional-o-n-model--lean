module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Total

/-! Extract one signed coefficient simultaneously in the original dual row and in the quotient of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

variable {X : Type} [AddCommGroup X] [Module ℝ X] {N J : ℕ}
    {P V₀ : ∀ i, ℕ → X → Hilbert (q i)}
    {F T : ∀ i, ℕ → X → Reverse.Row A (S i)} {x : I → X} {ξ : X}

theorem recover (hy : PositiveScale l y) (hn : n < N) (hJ : 8*(n+1) < J)
    {M : ℕ} (hk : index J n + k < M) (hP : ∀ i, ∀ d < N, Update.Power.Form (d+1) (P i d))
    (hF : ∀ i, ∀ d < N, Update.Power.Form (d+1) (F i d))
    (h : ∀ c : ℕ, 0 < c → Price l y hh S M
      (fun i => difference (P i) (V₀ i) (x i) ξ N J (c*y i))
      (fun i => difference (F i) (T i) (x i) ξ N J (c*y i))) :
    Accurate l y hh S k
      (fun i => slope (n+1) (P i n) (x i) ξ - V₀ i n (x i))
      (fun i => slope (n+1) (F i n) (x i) ξ - T i n (x i)) := by
  let w (c : ℕ) := Update.Power.weight (degree N J) (index J n) c
  let Y (c : ℕ) (i : I) := difference (P i) (V₀ i) (x i) ξ N J (c*y i)
  let L (c : ℕ) (i : I) := difference (F i) (T i) (x i) ξ N J (c*y i)
  have hc (c : ℕ) : Price l y hh S M (Y c) (L c) := by
    cases c with
    | zero => simpa only [Y,L,Nat.cast_zero,zero_mul,zero] using Price.zero hy hh S M
    | succ c => exact h _ (Nat.succ_pos c)
  have ht := Price.sum (T := range (degree N J+1))
    (X := fun c i => w c • Y c i) (F := fun c i => w c • L c i)
    hy (fun c _ => (hc c).scale hy (w c))
  refine (ht.divide hy hk).congr ?_ ?_
  · filter_upwards [hy.pos] with i hi
    exact (first_order (P i) (V₀ i) (hP i) (x i) ξ hn hJ hi).symm
  filter_upwards [hy.pos] with i hi
  exact (first_order (F i) (T i) (hF i) (x i) ξ hn hJ hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
