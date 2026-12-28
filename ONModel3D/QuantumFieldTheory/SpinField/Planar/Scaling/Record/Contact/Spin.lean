module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Plateau

/-! Endpoint averaging leaves the same axial normalization for
ordinary and marked bridge words. A two-bridge indicator has exactly
the normalized cost used for the packing argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Threshold
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {ν : State} {N j : ℕ}

@[expose] noncomputable def unit (ν : State) (j : ℕ) : ℝ :=
  (((window j).card : ℝ) * axial ν (2^j))⁻¹

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) : 0 < unit ν j := by
  have hc : 0 < ((box (2^j)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have ha := axial_pos hν (2^j)
  rw [unit,window,Finset.card_product,Nat.cast_mul]
  positivity

@[expose] noncomputable def ordinary (ν : State) (N j : ℕ) : Table N where
  value u := ENNReal.ofReal (unit ν j) * weight betaChi_pos.le j u
  finite := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weight_finite betaChi_pos.le N j)

theorem ordinary_cost (hν : IsFreeBoundaryState betaChi ν)
    {f : Leg N → Leg N → ℕ} (hf : ∀ u v, f u v ≤ 1) :
    (ordinary ν N j).joint (ordinary ν N j) (fun u v => f u v = 1) = cost ν j f := by
  have he : (ordinary ν N j).jointRaw (ordinary ν N j) (fun u v => f u v = 1) =
      (ENNReal.ofReal (unit ν j))^2 * pair betaChi_pos.le j f := by
    simp only [Table.jointRaw,ordinary,pair,← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => tsum_congr fun v => ?_
    have hh := hf u v
    rcases (show f u v = 0 ∨ f u v = 1 by omega) with h | h
    · simp [h]
    simp only [h,ite_true,Nat.cast_one,one_mul]
    rw [sq,mul_mul_mul_comm]
  rw [Table.joint,he,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (unit_pos hν j).le,cost,mean,unit]
  simp only [div_eq_mul_inv,mul_inv,inv_pow,mul_pow]
  ring

theorem ordinary_hit (hν : IsFreeBoundaryState betaChi ν) (a A : ℝ) (N j t : ℕ) (z : Site) :
    (ordinary ν N j).read (fun u => visit a A j t z u = 1) =
      Thermal.Length.meanHit betaChi_pos.le a A N t j z / axial ν (2^j) := by
  have he : (ordinary ν N j).raw (fun u => visit a A j t z u = 1) =
      ENNReal.ofReal (unit ν j) *
        ∑' u : Leg N, (visit a A j t z u : ℝ≥0∞) * weight betaChi_pos.le j u := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun u => by
      have hv : visit a A j t z u = 0 ∨ visit a A j t z u = 1 := by
        unfold visit
        split <;> simp
      rcases hv with h | h <;> simp [ordinary,h]
  rw [Table.read,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (unit_pos hν j).le,
    ← read_mean,unit]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
