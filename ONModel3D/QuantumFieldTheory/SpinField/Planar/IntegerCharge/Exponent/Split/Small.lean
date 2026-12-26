module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Triangle

/-! Average the triangle over one annulus shared by both near legs.
The long two-point factors cancel at the outer scale. No location
assumption on the other positive leg is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem small (h : Magnetic ν S z μ Δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i j : ℕ, i+5 ≤ j → rate ν j ≤ ε * rate ν i →
      ∀ x y u v : Site, Band j x u → Band j x v → ‖u-v‖ ≤ (2 : ℝ)^i →
        rate ν i * U ν x y u v ≤ C * (U ν x y u u + U ν x y v v) := by
  obtain ⟨ε,d,hε,hd,hm⟩ := mean h
  obtain ⟨c,C,hc,hC,hp⟩ := pair h
  refine ⟨ε,C / (d*c),hε,div_pos hC (mul_pos hd hc),?_⟩
  intro i j hij hr x y u v hu hv huv
  obtain ⟨E,hE,hs⟩ := shell i u v huv
  have hcard : 0 < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE
  obtain ⟨_,_,hlo,hhi⟩ := hp j
  have hs' := mass_pos h.free j
  have hl (w : Site) (hw : w ∈ E) : c * mass ν j ≤ twoPoint ν (x-w) :=
    hlo _ (shell_close hij (hs w hw).1 hu)
  have hb := average h.free (mul_pos hc hs') (mul_pos hC hs') (mul_pos hd (rate_pos h.free i))
    hcard hl (hhi _ hu.1) (hhi _ hv.1)
    (hm i j hij hr x y u hu E hE (fun w hw => (hs w hw).1))
    (hm i j hij hr x y v hv E hE (fun w hw => (hs w hw).2))
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hd hc)]
  apply le_of_mul_le_mul_left _ hs'
  calc
    _ = d * rate ν i * (c * mass ν j) * U ν x y u v := by ac_rfl
    _ ≤ C * mass ν j * (U ν x y u u + U ν x y v v) := hb
    _ = _ := by ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
