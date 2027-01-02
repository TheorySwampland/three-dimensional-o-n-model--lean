module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the joint terminal price by the product of two local free prices. The exterior error comes from replacing each original factor only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Critical NonGaussian MeasureTheory Finset Stress.Fixed Stress.Fixed.Construction
open TreeJet WordJet
open Recovery.Letter (Sensor)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : Finset Site} {D E : Set Site} {m n L k : ℕ} {p q : Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) I} {U : Kernel (↥S → A) J}
    {C r δ η H e : ℝ} {f : I → Direction} {g : J → Direction}

theorem fare (h : TwoBox ν C) (hv : Measured P ν Q)
    (ht : T.Uses D) (hu : U.Uses E) (hd : Disjoint D E)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hT : T.Housed P p m) (hU : U.Housed P q n)
    (hs : Disjoint (StatisticalMechanics.move p (box (4*m))) (StatisticalMechanics.move q (box (4*n))))
    (f : I → Direction) (g : J → Direction) :
    Q.fare (T.join U) k r (fun z => f z.1*g z.2) ≤
      C * ((T.reference P p m m).mass k r f * (U.reference P q n n).mass k r g) :=
  (sum_le_sum (s := univ) fun (z : I × J) _ => mul_le_mul_of_nonneg_left
    (map_mul_le_mul (testNorm k r) (f z.1) (g z.2))
    (Q.charge_nonneg (T.join U) z)).trans
      (physical h hv ht hu hd hm hn hT hU hs
        (fun i => testNorm k r (f i)) (fun j => testNorm k r (g j))
        (fun _ => apply_nonneg ..) (fun _ => apply_nonneg ..))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem joint {X Y : (↥S → A) → Direction} {Z : ℝ}
    (hx : Prediction Q k r D T X f H e) (hy : Prediction Q k r E U Y g H e)
    (hd : Disjoint D E) (hδ : 0 ≤ δ)
    (hp : Q.Faithful (T.join U) k r δ η)
    (hz : Q.fare (T.join U) k r (fun z => f z.1*g z.2) ≤ Z) :
    testNorm k r (Q.law (X * Y)) ≤ (1+δ)*Z + (η*H^2 + 2*e*H) := by
  have he := (hx.link.mul hy.link hd).close
  rw [report_mul] at he
  have hH := hx.link.left.nonneg
  have hu := hp.bound (fun z => f z.1*g z.2) (mul_nonneg hH hH) (fun z =>
    (map_mul_le_mul ..).trans (mul_le_mul (hx.bound _) (hy.bound _) (apply_nonneg ..) hH))
  rw [← sub_add_cancel (Q.law (X*Y)) (Q.law (report (T.join U) (fun z => f z.1*g z.2)))]
  exact (map_add_le_add ..).trans ((add_le_add he (hu.trans (add_le_add
    (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1+δ)) le_rfl))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
