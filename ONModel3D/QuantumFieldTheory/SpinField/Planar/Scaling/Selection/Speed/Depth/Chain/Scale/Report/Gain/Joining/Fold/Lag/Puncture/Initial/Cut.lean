module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Predict a product on disjoint inner rings. The uniform magnetic bound permits a single translated free-box cut for the scalar first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

section

open Finset TreeJet WordJet PowerSeries
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {Ω A I J Y : Type} [Fintype Ω] [Fintype A] [Fintype I] [Fintype J] [Fintype Y]
    {k : ℕ} {r δ η c d e b M Z : ℝ}
    {f : I → Direction} {g : J → Direction}

section

variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

theorem marginal (o : Y) (y : J) :
    ∑ i, Q.conditional T (P.join V) o (i,y) = Q.conditional T V o y := by
  simp only [Model.conditional,div_eq_mul_inv,← sum_mul]
  congr 1
  simp only [Model.charge,Model.mass,Kernel.join]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul,P.total,one_mul]

theorem product_average (o : Y) (hf : ∀ i, testNorm k r (f i) ≤ M) :
    Q.average T (P.join V) (fun z => testNorm k r (f z.1*g z.2)) o ≤
      M*Q.average T V (fun y => testNorm k r (g y)) o := by
  rw [Model.average,Model.average,Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← marginal Q T P V o y,mul_left_comm M,sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Q.conditional_nonneg ..)
  exact (map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right (hf i) (apply_nonneg ..))

theorem product_mass (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (E : Scalar.Charge Y)
    (hf : ∀ i, testNorm k r (f i) ≤ M) :
    E.mass k r (Q.predict T (P.join V) k r δ (fun z => f z.1*g z.2)) ≤
      3*(M*E.mean (Q.average T V (fun y => testNorm k r (g y)))) := by
  have h (o : Y) := (Scalar.mean_projection (Q := Q) (T := T) (P := P.join V)
    (k := k) (r := r) hd hu (fun z => f z.1*g z.2) o).trans
      (mul_le_mul_of_nonneg_left (product_average Q T P V o hf) (by norm_num))
  refine (E.mean_mono h).trans_eq ?_
  simp only [Scalar.Charge.mean,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end

section

variable {S : Finset Site} {P : Kernel (↥S → A) I} {V : Kernel (↥S → A) J}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) Y} {D E U : Set Site}
    {X X' : (↥S → A) → Direction}

theorem product_prediction (h : Prediction Q k r D P X f c e)
    (h' : Prediction Q k r E V X' g d b)
    (he : Disjoint D E) (hs : D ∪ E ⊆ U)
    (hp : Passage Q k r δ η U T (P.join V)) (hδ : 0 ≤ δ) (hu : δ ≤ 1/2) (hη : 0 ≤ η) :
    Prediction Q k r U T (X*X') (Q.predict T (P.join V) k r δ (fun z => f z.1*g z.2))
      (3*(c*d)) (e*d+c*b+η*(c*d)) := by
  have h₀ := (h.link.mul h'.link he).mono hs le_rfl le_rfl
  rw [report_mul] at h₀
  have hi : Prediction Q k r U (P.join V) (X*X') (fun z => f z.1*g z.2)
      (c*d) (e*d+c*b) :=
    ⟨h₀,fun z => (map_mul_le_mul _ _ _).trans
      (mul_le_mul (h.bound z.1) (h'.bound z.2) (apply_nonneg ..) h.link.left.nonneg)⟩
  exact hi.advance hp hδ hu hη

end

omit [Fintype I] [Fintype J] in
theorem product_color {a : Group3 → Equiv.Perm I} {b : Group3 → Equiv.Perm J}
    {u : Fin 2 → I → Direction} (hu : Expense.Colored a k u)
    (hg : ∀ z : Group3, z.1 = 1 → ∀ y, Expense.Same k (g (b z y)) (g y)) :
    Expense.Colored (fun z => (a z).prodCongr (b z)) k (fun i y => u i y.1*g y.2) := by
  intro z hz i y
  rw [← mul_assoc]
  exact (hu z hz i y.1).mul (hg z hz y.2)

end

section

open Finset MeasureTheory TreeJet WordJet
open Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Thermal.Exclusion.Wall.Prediction (Pin)
open StatisticalMechanics (move)
open scoped Classical

variable {A I J Y : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype Y]
    {k L n m : ℕ} {r δ η M Z H : ℝ} {S : Finset Site} {c z : Site}
    {f : I → Direction} {g : J → Direction}
    {P : Sensor A 0 L} {Q : Model (↥S → A)} {T : Kernel (↥S → A) Y}
    {V : Kernel (↥S → A) J} {R : Kernel (↥S → A) I}

theorem translated (hp : 0 < H) (hH : Pin H) (hn : 1 ≤ n)
    (hl : StatisticalMechanics.move (c-z) (box (4*n)) ⊆ box (4*m)) (hv : V.Housed P c n)
    (u : J → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (V.reference P z m m).mean u ≤ H*(V.reference P c n n).mean u := by
  have he (σ : SpinConfiguration 2) :
      V.shifted P c u (StatisticalMechanics.shift (c-z) σ) = V.shifted P z u σ := by
    unfold Kernel.shifted
    simp only [Function.comp_apply]
    apply congrArg (V.value P u)
    funext x
    unfold StatisticalMechanics.shift
    congr 1
    abel
  have hh := Chain.finite_one hp hH hn (V.shifted_bounded P c u) (hv u) hl
  rw [Kernel.reference_mean,Kernel.reference_mean]
  simpa only [he,abs_of_nonneg (V.shifted_nonneg P z hu _),
    abs_of_nonneg (V.shifted_nonneg P c hu _)] using hh

theorem shifted_mass (hp : 0 < H) (hH : Pin H) (hn : 1 ≤ n) (hm : 0 < m)
    (hl : StatisticalMechanics.move (c-z) (box (4*n)) ⊆ box (4*m)) (hv : V.Housed P c n)
    (hr : Residual Q T V P z m η) (hZ : 0 ≤ Z) (hg : ∀ y, testNorm k r (g y) ≤ Z) :
    (T.reference P z m m).mean (Q.average T V (fun y => testNorm k r (g y))) ≤
      H*(V.reference P c n n).mass k r g + η*Z :=
  (hr.advance hm _ hZ (fun y => (abs_of_nonneg (apply_nonneg ..)).trans_le (hg y)) m).trans
    (add_le_add (translated hp hH hn hl hv _ (fun _ => apply_nonneg ..)) le_rfl)

theorem measured_product (hp : 0 < H) (hH : Pin H) (hn : 1 ≤ n) (hm : 0 < m)
    (hl : StatisticalMechanics.move (c-z) (box (4*n)) ⊆ box (4*m)) (hv : V.Housed P c n)
    (hr : Residual Q T V P z m η)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hM : 0 ≤ M) (hf : ∀ i, testNorm k r (f i) ≤ M)
    (hZ : 0 ≤ Z) (hg : ∀ y, testNorm k r (g y) ≤ Z) :
    (T.reference P z m m).mass k r (Q.predict T (R.join V) k r δ (fun b => f b.1*g b.2)) ≤
      3*(M*(H*(V.reference P c n n).mass k r g + η*Z)) := by
  refine (product_mass Q T R V hd hu _ hf).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (shifted_mass hp hH hn hm hl hv hr hZ hg) hM) (by norm_num)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
