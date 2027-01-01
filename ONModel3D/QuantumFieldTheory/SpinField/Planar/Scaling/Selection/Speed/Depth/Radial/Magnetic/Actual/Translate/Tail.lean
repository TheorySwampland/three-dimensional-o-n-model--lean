module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Lift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The zero degree needs only an additive margin. At positive
degree keep the usual support factor at each of finitely many steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset Reference UniqueCFT.Report Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update (Layers posterior)
open Actual.Update.Ring (input input_two input_le span span_pos moment_iff Step start)
open Actual.Update.Dual (reading reading_apply Priced)
open Reverse (normAt normAt_nonneg normAt_mono lift mass)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m N n s l r a d k M : ℕ} {u v : Site}
    {H : Layers A} {δ D c C ρ B : ℝ} {ν : ProbabilityMeasure Ω}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {F : Reverse.Row A N} {η : ℝ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

def Margin (d n M : ℕ) := n+34 ≤ M ∧ (0 < d → span d*n ≤ M)

theorem tail (hν : IsFreeBoundaryState betaChi ν) (hr : Update.Ring.Physical ν η)
    (m d k a : ℕ) (hm : 0 < m) (hk : 0 < k) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ R : ℕ,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {N : ℕ} {F : Reverse.Row A N} {B : ℝ} {H : Layers A},
      Step ν hc q z η → Step ν hc q z (display hν).choose →
      0 ≤ B → Priced z k a B F → Decays q (input d k) δ 1 H →
      ∀ {n M : ℕ}, R ≤ M → Margin d n M → ∀ (hn : n ≤ M) (hs : M ≤ N) (f : Reverse.Test A n),
        Moment (table q hq (box n)) (input d k) 1 f →
        |reading hc hq d H F (lift (hn.trans hs) f) -
          F (lift hs (posterior hc hq M d H (lift hn f)))| ≤ B*(1+N)^a*(C*exp (-(c*M))) := by
  by_cases he : d = 0
  · subst d
    obtain ⟨ρ,hρ,h⟩ := prediction hν m k hm hk
    obtain ⟨R,hR⟩ := eventually_atTop.1 h
    refine ⟨ρ,hρ,1,one_pos,R,?_⟩
    intro A _ _ _ _ q z K hc hq hz N F B H _ ht hB hp _ n M hM hi hn hs f hf
    have hv := hR M hM hc hq hz (H := H) ht hi.1 hn hs hf
    rw [reading_apply,← map_sub]
    have hu := hp N le_rfl (posterior hc hq N 0 H (lift (hn.trans hs) f) -
      lift hs (posterior hc hq M 0 H (lift hn f)))
    rw [Reverse.lift_self] at hu
    rw [one_mul]
    exact hu.trans (mul_le_mul_of_nonneg_left ((moment_iff hz hk _).mp hv) (by positivity))
  obtain ⟨c,hc',_,_,R,h⟩ := Update.Dual.result hr m d k a hk hd one_pos
  have hn := Reverse.mass_nonneg a c
  refine ⟨c,hc',2^a*mass a c+1,by positivity,R,?_⟩
  intro A _ _ _ _ q z K hc hq hz N F B H ht _ hB hp hH n M hM hi hn hs f hf
  have hu := (h hc hq hz ht hH hp hB).2 M hM hs n (hi.2 (Nat.pos_of_ne_zero he)) hn f
  refine hu.trans ((mul_le_of_le_one_right (by positivity)
    ((moment_iff hq (Update.Ring.input_pos d hk) f).mp hf)).trans ?_)
  exact mul_le_mul (le_mul_of_one_le_right hB
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
    (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
