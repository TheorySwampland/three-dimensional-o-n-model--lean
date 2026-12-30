module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Time
import Mathlib.Tactic.Linarith

/-! The two orders have different splits into words. Place the same central letter last on the left or first on the right and translate the stress to the corresponding side of zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.WardFlux.Single (Fields)
open Selection.Network.Eliminate.Origin.Cap
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b e q : ℝ}
    {L : Fin m → Letter} {B : Fin n → Letter} {c : Letter}

private theorem sheet_cast {p k : ℕ} (h : p = k)
    (G : ScalarStressKernel 2 (Fin 2)) (Q : FieldLaw 2) (K : Fin k → Letter)
    (d : Fin k → ℝ) (s : ℝ) (z : ℂ) :
    sheet G Q (K ∘ Fin.cast h) (d ∘ Fin.cast h) s z = sheet G Q K d s z := by
  subst p
  rfl

theorem gap_left (x : Fin m → ℝ) (y : Fin n → ℝ) (a b e : ℝ) :
    gap x (Fin.cons 0 (lift y b)) (a+e) e =
      fun i => surround x y (a+2*e) b i + e := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [gap,surround,Fin.append_left]; linarith
  | right j =>
    cases j using Fin.cases with
    | zero => simp [gap,surround]
    | succ j => simp only [gap,surround,Fin.append_right,lift,Fin.cons_succ]; linarith

theorem gap_right (x : Fin m → ℝ) (y : Fin n → ℝ) (a b e : ℝ) :
    gap (Fin.snoc (lift x a) 0) y e (b+e) =
      (fun i => surround x y a (b+2*e) i + -e) ∘ Fin.cast (Nat.succ_add_eq_add_succ m n) := by
  have he : (fun i => -(e + (Fin.snoc (lift x a) 0 : Fin (m+1) → ℝ) i)) =
      Fin.snoc (fun i => -(e+(a+x i))) (-e) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast i => simp [Fin.snoc_castSucc,lift]
  rw [gap,he,Fin.append_left_snoc]
  refine congrArg (· ∘ Fin.cast (Nat.succ_add_eq_add_succ m n)) ?_
  funext i
  cases i using Fin.addCases with
  | left i => simp only [surround,Fin.append_left]; linarith
  | right j =>
    cases j using Fin.cases with
    | zero => simp [surround]
    | succ j => simp only [surround,Fin.append_right,lift,Fin.cons_succ]; linarith

theorem gap_zero (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) :
    gap x (Fin.cons 0 (lift y b)) a 0 = surround x y a b := by
  simpa using gap_left x y a b 0

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)

variable (hx : Separated x) (hy : Separated y) (ha : 0 < a) (hb : 0 < b)
include hx hy ha hb

theorem sheet_left (L : Fin m → Letter) (B : Fin n → Letter) (c : Letter) (he : 0 < e)
    (z : ℂ) :
    sheet (Element.G X) g.Q (Fin.append L (Fin.cons c B))
      (gap x (Fin.cons 0 (lift y b)) (a+e) e) 0 z =
    sheet (Element.G X) g.Q (join L B c) (surround x y (a+2*e) b) (-e) z := by
  have hs := (path_left hx hy ha hb).away e he
  rw [neg_one_mul] at hs
  have ht := sheet_shift X (join L B c) ((path_left hx hy ha hb).injective e he.le) hs e z
  rw [neg_add_cancel] at ht
  rw [gap_left]
  exact ht

theorem sheet_right (L : Fin m → Letter) (B : Fin n → Letter) (c : Letter) (he : 0 < e)
    (z : ℂ) :
    sheet (Element.G X) g.Q (Fin.append (Fin.snoc L c) B)
      (gap (Fin.snoc (lift x a) 0) y e (b+e)) 0 z =
    sheet (Element.G X) g.Q (join L B c) (surround x y a (b+2*e)) e z := by
  have hs := (path_right hx hy ha hb).away e he
  rw [one_mul] at hs
  have ht := sheet_shift X (join L B c) ((path_right hx hy ha hb).injective e he.le) hs (-e) z
  rw [add_neg_cancel] at ht
  rw [gap_right,Fin.append_left_snoc,sheet_cast]
  exact ht

include X in
theorem continuous_motion (K : Fin (m+(n+1)) → Letter) :
    HasDerivAt (fun e => moment g.Q K (surround x y (a+e) (b-e)))
      (slope g.Q K (surround x y a b) (center m n)) 0 := by
  refine (moment_deriv X K (surround_injective hx hy ha hb) (center m n)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos ha) hb] with e he
  have h₁ : 0 < a+e := by linarith [he.1]
  have h₂ : 0 < b-e := sub_pos.mpr he.2
  rw [vary_surround,moment_shift X K (surround_injective hx hy h₁ h₂)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
