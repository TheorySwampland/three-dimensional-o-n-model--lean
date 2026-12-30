module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common polynomial bound controls the volume of
each local box and its second moment. On sufficiently small scales
all these boxes fit inside the inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Meet.Reading (record)
open Filter MeasureTheory Reference
open Real
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : ℕ → Letters A} {n K k M z J a : ℕ} {d x τ N C y v ε γ : ℝ}

open Trace (Poly)

def inner (d y : ℝ) := ⌊d^(-y)⌋₊
def outer (d y v : ℝ) := inner d y + 4*inner d v

structure Size (a n : ℕ) (d y D : ℝ) (H : ℕ) : Prop where
  fits : n ≤ inner d y
  cells : (2*(n:ℝ)+1)^3 ≤ D*(1-log d)^H
  span : d^(-y) ≤ 2*(inner d y:ℝ)+1
  weight : ((1+(n:ℝ))^a)^2 ≤ D*(1-log d)^H

theorem sizes (hC : 1 ≤ C) (J a : ℕ) (hy : 0 < y) :
    ∃ (D : ℝ) (H : ℕ), C ≤ D ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∀ n : ℕ, (n:ℝ) ≤ C*(1-log d)^J → Size a n d y D H := by
  let f (d : ℝ) := C*(1-log d)^J
  have hf : Poly f := by
    refine ⟨C,hC,J,?_⟩
    filter_upwards [Trace.close_to_zero one_pos] with d hd
    exact ⟨mul_nonneg (zero_le_one.trans hC)
      (pow_nonneg (zero_le_one.trans (Trace.log_large hd.1 hd.2.le)) _),le_rfl⟩
  have ht : Poly (fun d => (2*f d+1)^3) :=
    (((Poly.const zero_le_two).mul hf).add (Poly.const zero_le_one)).pow 3
  have hu : Poly (fun d => ((1+f d)^a)^2) :=
    (((Poly.const zero_le_one).add hf).pow a).pow 2
  obtain ⟨D,_,H,h⟩ := ht.add hu
  refine ⟨max C D,H,le_max_left _ _,?_⟩
  filter_upwards [h,hf.absorb hy,Trace.close_to_zero one_pos] with d hh hb hd n hn
  change (n:ℝ) ≤ f d at hn
  have hn' : 0 ≤ f d := (Nat.cast_nonneg _).trans hn
  have hs := hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right C D)
    (pow_nonneg (zero_le_one.trans (Trace.log_large hd.1 hd.2.le)) _))
  refine ⟨Nat.le_floor (hn.trans ?_),?_,?_,?_⟩
  · rw [rpow_neg hd.1.le,← one_div,le_div_iff₀ (rpow_pos_of_pos hd.1 _)]
    exact hb
  · exact (pow_le_pow_left₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left hn zero_le_two) le_rfl) 3).trans
        ((le_add_of_nonneg_right (sq_nonneg _)).trans hs)
  · refine (Nat.lt_floor_add_one (d^(-y))).le.trans (add_le_add ?_ le_rfl)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two
  exact (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hn) a) 2).trans
      ((le_add_of_nonneg_left (by positivity)).trans hs)

theorem Size.moment {D : ℝ} {H : ℕ} (h : Size a n d y D H) {p q : Letters A}
    (hd : distance 2 a p q ≤ d) :
    (record p q (box n)).moment 2 ≤ D*(1-log d)^H*d^2 := by
  have hb : 0 ≤ (1+(n:ℝ))^a := by positivity
  refine (Report.moment_le (by decide : 0 < 2) a p q n).trans
    ((pow_le_pow_left₀ (mul_nonneg hb (distance_nonneg ..))
      (mul_le_mul_of_nonneg_left hd hb) 2).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h.weight (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
