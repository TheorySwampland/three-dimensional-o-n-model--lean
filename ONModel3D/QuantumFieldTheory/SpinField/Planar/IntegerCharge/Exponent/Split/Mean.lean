module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Cancel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Signal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Column

/-! Translate the shell to the endpoint of the short pair. The
directed column sum costs the ordinary box mass, while the initial
row supplies the second harmonic amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision
open Critical (slidingConstant slidingConstant_pos)
open Threshold.Window (columnFactor columnFactor_pos column_upper)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem enlarged (hν : IsFreeBoundaryState betaChi ν) {i : ℕ} {E : Finset Site}
    (hE : ((2:ℝ)^i)^3 ≤ E.card) :
    boxSum ν (2^(i+5)) ≤ slidingConstant * 32^2 * (E.card * mass ν i) := by
  have hs := slidingConstant_pos
  have hm := mass_pos hν i
  have he : ((2:ℝ)^i)^3 * mass ν i = boxSum ν (2^i) := by
    unfold mass Fusion.A
    rw [Nat.cast_pow, Nat.cast_two, mul_div_cancel₀ _ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hm.le)
    (by positivity))
  rw [he, pow_add, mul_comm ((2:ℕ)^i), show (2:ℕ)^5 = 32 by decide]
  simpa only [Nat.cast_ofNat] using NearLeg.box_multiple hν
    (by positivity : 0 < (2:ℕ)^i) (by decide : 0 < 32)

private theorem columns (h : Magnetic ν S z μ Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {i j : ℕ}, i+5 ≤ j → ∀ {x u : Site}, Band j x u →
      ∀ {E : Finset Site}, ((2:ℝ)^i)^3 ≤ E.card → (∀ z ∈ E, Shell i u z) →
        ∀ w ∈ E, (∑ z ∈ E, Bridge.background ν (x-u) (z-u) (w-u)) ≤
          K * (E.card * mass ν i) := by
  obtain ⟨c,C,hc,hC,hp⟩ := pair h
  have hd := div_pos hc hC
  have hk := columnFactor_pos hc hd
  have hs := slidingConstant_pos
  refine ⟨columnFactor c (c/C) * (slidingConstant * 32^2),by positivity,?_⟩
  intro i j hij x u hx E hE hzone w hw
  obtain ⟨ha,hb,hl,_⟩ := hp j
  have ht : c/C * Threshold.axial ν (2^j) ≤ twoPoint ν (x-u) :=
    (mul_le_mul_of_nonneg_left hb hd.le).trans
      ((show c/C * (C * mass ν j) = c * mass ν j by field_simp).le.trans
        (hl _ (by linarith only [hx.2,show 0 < (2:ℝ)^j by positivity])))
  have hn : ((2^j : ℕ) : ℝ) ≤ ‖x-u‖ := by
    simpa only [Nat.cast_pow,Nat.cast_two] using hx.1
  have hi : (2:ℕ)^(i+5) ≤ 2^j := Nat.pow_le_pow_right (by decide) hij
  rw [mul_assoc (columnFactor ..)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (enlarged h.free hE) hk.le)
  rw [← Finset.sum_image (f := fun t => Bridge.background ν (x-u) t (w-u))
    (g := fun z => z-u) fun _ _ _ _ he => sub_left_inj.mp he]
  refine column_upper h.free (by positivity) hi hc hd ha hn ht ?_ (Finset.mem_image_of_mem _ hw)
  intro t hmem
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
  exact hzone z hz

theorem mean (h : Magnetic ν S z μ Δ) :
    ∃ ε d : ℝ, 0 < ε ∧ 0 < d ∧ ∀ i j : ℕ, i+5 ≤ j → rate ν j ≤ ε * rate ν i →
      ∀ x y u : Site, Band j x u → ∀ E : Finset Site, ((2:ℝ)^i)^3 ≤ E.card →
        (∀ z ∈ E, Shell i u z) →
        d * rate ν i * (∑ z ∈ E, U ν x y u z) ≤ E.card * U ν x y u u := by
  obtain ⟨ε,d,hε,hd,hs⟩ := signal h
  obtain ⟨K,hK,hcol⟩ := columns h
  refine ⟨ε,d/(4*K),hε,by positivity,?_⟩
  intro i j hij hr x y u hx E hE hzone
  have hm := mass_pos h.free i
  have hb := cancel h.free x y u E (mul_pos hd (amp_pos h.free i))
    (show 0 ≤ K * (E.card * mass ν i) by positivity)
    (fun w hw => hs i j hr x u w hx (hzone w hw)) (hcol hij hx hE hzone)
  rw [rate, div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hb.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
