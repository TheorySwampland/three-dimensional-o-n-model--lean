module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Total

/-! Extract a first directional coefficient at a common family of interior nodes in the shift quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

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

open Perturb.Pick (Price Accurate)
open Actual.Residual (absorb_nat)

open Actual.Update.Power (extract)
open Perturb.Pick (evaluate)

theorem Error.first {f : ∀ i, ℝ → Hilbert (q i)}
    (hy : PositiveScale l y) (hf : ∀ᶠ i in l, Curve d (f i))
    (h : ∀ j ∈ range (d+1), Error l y hh n (fun i => f i (step d*j))) :
    Error l y hh n (fun i => extract d 1 (f i)) := by
  let w := Actual.Update.Power.weight d 1
  have ht := Error.sum (T := range (d+1)) (X := fun j i => w j • f i (step d*j))
    hy (fun j hj => (h j hj).scale hy (Bounded.const _ (w j)))
  exact (ht.scale hy (Bounded.const _ (step d)⁻¹)).congr
    (hf.mono fun _ h => (h.first (step_pos d).ne').symm)

theorem Error.remove (h : Error l y hh n (fun i => y i^d • V i))
    (hy : PositiveScale l y) (hk : d+k < n) : Error l y hh k V := by
  have ht := (h.price hy).divide hy hk
  exact (Error.make ht.2).congr
    (hy.pos.mono fun _ hp => inv_smul_smul₀ (pow_pos hp _).ne' _)

theorem Error.estimate (h : Error l y hh n V) (hy : PositiveScale l y) (hk : k < n)
    (j : ℕ) (hj : 2 ≤ j) :
    ∃ e > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ i in l,
      Rep (hh i) j e (y i^k) b (y i^(-(u:ℝ))) (V i) := by
  obtain ⟨e,he,b,hb,u,C,_,ht⟩ := h j hj
  refine ⟨e,he,b,hb,u,?_⟩
  filter_upwards [ht,absorb_nat hy hk C] with i ht ha
  exact ht.mono le_rfl le_rfl ha le_rfl le_rfl

theorem Error.evaluate {X : Type} [AddCommGroup X] [Module ℝ X]
    {P W : ∀ i, ℕ → X → Hilbert (q i)} {x : I → X}
    (hy : PositiveScale l y) (h : ∀ j < d,
      Error l y hh n (fun i => P i j (x i) - W i j (x i))) :
    Error l y hh n (fun i => evaluate (P i) (x i) d (y i) - evaluate (W i) (x i) d (y i)) := by
  simp only [Perturb.Pick.evaluate,← sum_sub_distrib,← smul_sub,← pow_mul]
  exact Error.sum hy (fun j _ => (h j.val j.isLt).scale hy (Bounded.pow hy _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
