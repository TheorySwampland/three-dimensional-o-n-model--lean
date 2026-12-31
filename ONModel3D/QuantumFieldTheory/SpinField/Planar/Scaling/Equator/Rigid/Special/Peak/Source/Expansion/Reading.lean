module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Packing
import Mathlib.Tactic.FinCases

/-! Evaluate the exterior tests with up to two signed guards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Equator.Quiet.Profile.Price (Hole Paid Packing Rate bundle)
open Critical NonGaussian

variable {F : Frame} {f g : Point 2 → ℝ} {B M N C : ℝ}
    {T : Finset Site} {Y : Observable} {q b : Hole}

theorem direct_test (h : Segment F f g B M) (hC : Rate C) (hy : Direct F B T Y N) :
    Test F f g Y (N*M) := by
  have ht := test h hC hy (q := Fin.elim0) (s := (Finset.univ : Finset (Fin 0)))
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [show bundle Fin.elim0 Finset.univ Y = Y by funext σ; simp [bundle]] at ht
  simpa using ht

theorem single_test (h : Segment F f g B M) (hC : Rate C) (hy : Direct F B T Y N)
    (ha : Avoids F f g q) (hh : Disjoint T q.guard) :
    Test F f g (q.value * Y) (C * q.charge * N * M) := by
  have ht := test h hC hy (q := fun _ : Unit => q) (s := {()})
    (fun _ _ => ha) (fun _ _ => hh) (fun _ _ _ _ he => (he (Subsingleton.elim ..)).elim)
  rw [show bundle (fun _ : Unit => q) {()} Y = q.value * Y by funext σ; simp [bundle]] at ht
  simpa only [Finset.prod_singleton] using ht

theorem double_test (h : Segment F f g B M) (hC : Rate C)
    (ha : Avoids F f g q) (hb : Avoids F f g b) (hh : Disjoint q.guard b.guard) :
    Test F f g (q.value * b.value) (C * q.charge * (C * b.charge) * M) := by
  have ht := test h hC (Direct.one F B) (q := ![q,b]) (s := Finset.univ)
    (by intro i _; fin_cases i; exact ha; exact hb)
    (fun _ _ => by simp) (by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j <;> simp [hh,hh.symm] at hij ⊢)
  rw [show bundle ![q,b] Finset.univ 1 = q.value * b.value by
    funext σ; simp [bundle,Fin.prod_univ_two]] at ht
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] using ht

theorem Test.mono (h : Test F f g Y N) (he : N ≤ M) : Test F f g Y M :=
  fun t ht b hb hb' => (h t ht b hb hb').trans he

theorem Segment.mass_series (h : Segment F f g B M) (hC : Rate C) :
    Series (M+M) (fun t => F.mass (affine f g t)) := by
  have ht := (direct_test h hC (Direct.one F B)).series h.smooth h.base h.direction
    (.of_continuous continuous_const)
  simpa only [one_mul,raw,Pi.one_apply,Frame.mass] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
