module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Trim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one clipped test supported by the common likelihood window. Price its errors in the two original input laws separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Chain.Scale.Report.Gain.Carrier.Spin (cut cut_bound)
open Chain.Scale.Report.Gain.Interior (sharp good)
open Reverse (Test normAt normAt_nonneg normAt_power)
open Actual.Whitney.Dual (gate)
open Meet (contrast)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {y : ℝ} {f g : Test A n} {a : ℕ}
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem reverse_gate (p q : Letters A) (n : ℕ) : gate p q n = gate q p n := by
  ext f x
  change sharp p q (box n) f x = sharp q p (box n) f x
  have he : Chain.Scale.Report.Gain.Interior.good p q (box n) x =
      Chain.Scale.Report.Gain.Interior.good q p (box n) x := by
    rw [Chain.Scale.Report.Gain.Interior.good,Chain.Scale.Report.Gain.Interior.good,
      Meet.contrast,Meet.contrast,abs_div,abs_div,abs_sub_comm (entries p (box n) x),
      add_comm (entries p (box n) x)]
  rw [sharp,sharp,he]

def clip (p q : Letters A) (y : ℝ) (f : Test A n) := gate p q n (cut y ∘ f)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem cap (p q : Letters A) (hy : 0 ≤ y) (f : Test A n) (x : Word A n) :
    |clip p q y f x| ≤ y :=
  Dual.gate_sup p q hy (fun _ => cut_bound hy _) x

include hp hq in
theorem clip_error (hk : 0 < k) (hd : 0 < d) (hy : 0 < y) (hu : y ≤ 1)
    (h : Chain.Scale.Report.distance (d*k) a p q ≤ y)
    (hl : 2*(3*((1+(n:ℝ))^a*y))^d ≤ y^(d-1))
    (hf : Moment (table p hp (box n)) ((d+1)*k) (y^2) f)
    (he : Moment (table q hq (box n)) k (y^d) (gate p q n f-g)) :
    Moment (table p hp (box n)) k (4*y^d) (f-clip p q y f) ∧
    Moment (table q hq (box n)) k (6*y^d) (g-clip p q y f) := by
  let G := cut y ∘ f
  have ht := trim hy hu hf
  have h₁ := Dual.lost hp hk hd h hy.le (f := G) (fun x => cut_bound hy.le _)
  rw [← reverse_gate] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hl hy.le)
  rw [← pow_succ',Nat.sub_add_cancel hd] at h₂
  have h₃ := Dual.gate_cost hp hq hk (f-G)
  have h₄ := (moment_iff hq hk _).mpr
    (h₃.trans (mul_le_mul_of_nonneg_left ((moment_iff hp hk _).mp ht) zero_le_two))
  constructor
  · refine ((ht.sub ((moment_iff hp hk _).mpr h₂) hk).mono (by ring_nf; exact le_rfl)).dom
      fun x => le_of_eq (congrArg abs ?_)
    change f x - gate p q n G x = (f x - G x) - (gate p q n G x - G x)
    ring
  refine ((h₄.sub he hk).mono (by ring_nf; exact le_rfl)).dom fun x =>
    le_of_eq (congrArg abs ?_)
  rw [map_sub]
  change g x - gate p q n G x =
    (gate p q n f x - gate p q n G x) - (gate p q n f x - g x)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end
