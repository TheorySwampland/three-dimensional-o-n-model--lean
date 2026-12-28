module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Witness

/-! At a charge record the ratio of the amplitude to the
axial value is bounded by the corresponding ratio at every earlier
radius, with its dyadic envelope in the numerator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Bridge
open Scaling.Collision (State)

open Scaling.Collision.Fusion (B)
open Scaling.Collision.Fusion.Estimate (far H Apart excess)

variable {ν : State} {a C Z K ρ : ℝ} {i j : ℕ} {u v w : Site}

private theorem product (hν : Active ν) (hZ : 1 ≤ Z) (hK : 0 < K)
    (hh : Axis.Estimate ν ρ (2^(j-4)) i Z)
    (hg : axial ν (2^(j-4)) ≤ K * axial ν (2^j))
    (hij : i+7 ≤ j) (hw : (↑(2^i:ℕ):ℝ) ≤ ‖w‖) (hu : (↑(2^j:ℕ):ℝ) ≤ ‖u‖)
    (hv : (↑(2^j:ℕ):ℝ) ≤ ‖v‖) :
    H ν 0 u w * twoPoint ν v ≤
      Z * K * axial ν (2^j) * width ν ρ i * axial ν (2^j) := by
  have h₀ := zero_lt_one.trans_le hZ
  have ha := hν.axial_pos (2^j)
  have hb := hν.width_pos ρ i
  rw [H,fourPoint_comm_right]
  rw [Nat.cast_pow,Nat.cast_two] at hw
  have hh' := hh w u hw ((margin (by omega) hij).trans hu)
  refine mul_le_mul (hh'.trans ?_) (hν.magnetic_order.le_axis hv)
    (hν.twoPoint_nonneg v) (by positivity)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg h₀.le) hb.le).trans_eq
    (by ring)

theorem triangle (hν : Active ν) (hZ : 1 ≤ Z) (hK : 0 < K)
    (hh : Axis.Estimate ν ρ (2^(j-4)) i Z)
    (hg : axial ν (2^(j-4)) ≤ K * axial ν (2^j))
    (hij : i+7 ≤ j) (hu : (↑(2^j:ℕ):ℝ) ≤ ‖u‖) (hv : (↑(2^j:ℕ):ℝ) ≤ ‖v‖)
    (hl : a * (axial ν (2^j) * B ν (2^j)) ≤ H ν 0 u v) :
    a * B ν (2^j) * axial ν (2^i) ≤
      2 * Z * K * width ν ρ i * axial ν (2^j) := by
  let w : Site := Pi.single 0 ((2^i:ℕ):ℤ)
  have hw : (↑(2^i:ℕ):ℝ) ≤ ‖w‖ := (NonGaussian.Threshold.Step.axis_norm _).ge
  have htr := Return.Label.origin_triangle hν u v w
  apply le_of_mul_le_mul_left _ (hν.axial_pos (2^j))
  have hx := (mul_le_mul_of_nonneg_right hl (hν.twoPoint_nonneg w)).trans
    (htr.trans (add_le_add (product hν hZ hK hh hg hij hw hu hv)
      (product hν hZ hK hh hg hij hw hv hu)))
  change axial ν (2^j) * (a * B ν (2^j) * twoPoint ν w) ≤ _
  linarith only [hx]

theorem bounded (N : ℕ) :
    ∃ D > (0:ℝ), ∀ (β : Band) (j : ℕ), j ≤ N →
      1 ≤ D * axial (XY.freeState β) (2^j) := by
  let e := axial (XY.freeState (betaChi/2)) (2^N)
  have he : 0 < e := free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _
  refine ⟨e⁻¹,inv_pos.mpr he,fun β j hj => ?_⟩
  rw [inv_mul_eq_div,le_div_iff₀ he,one_mul]
  exact (StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono
    (half_pos NonGaussian.Threshold.betaChi_pos).le β.property.1 _).trans
    ((Active.band β).regular.axial_antitone (Nat.pow_le_pow_right (by decide) hj))

theorem history (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) :
    ∃ Q > (0:ℝ), ∀ (β : Band) (i j : ℕ), i ≤ j →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-ρ) C (2^j) →
      B ν (2^j) * axial ν (2^i) ≤ Q * width ν ρ i * axial ν (2^j) := by
  obtain ⟨a,ha,N,hw⟩ := witness hρ hh hC
  obtain ⟨Z,hZ,hz⟩ := Axis.uniform hρ hh
  obtain ⟨K,hK,hk⟩ := shift hρ hh hC 4
  obtain ⟨M,hM,hm⟩ := shift hρ hh hC 7
  obtain ⟨D,hD,hd⟩ := bounded (max N 13)
  let Q := max (2*Z*K/a) (max D M)
  have hD' : D ≤ Q := (le_max_left ..).trans (le_max_right ..)
  have hM' : M ≤ Q := (le_max_right ..).trans (le_max_right ..)
  have hQ := hD.trans_le hD'
  refine ⟨Q,hQ,?_⟩
  intro β i j hij ν hr
  have hν := Active.band β
  have h₁ := hν.axial_pos (2^j)
  have h₂ := hν.width_pos ρ i
  have aux (h : axial ν (2^i) ≤ Q * axial ν (2^j)) :
      B ν (2^j) * axial ν (2^i) ≤ Q * width ν ρ i * axial ν (2^j) := by
    have he : B ν (2^j) ≤ width ν ρ i :=
      (hν.amplitude_antitone (Nat.pow_le_pow_right (by decide) hij)).trans
        (Long.Range.self_le_dyadicWeight ..)
    exact (mul_le_mul he h (hν.axial_nonneg _) h₂.le).trans_eq (by ring)
  rcases le_total j (max N 13) with hj|hj
  · exact aux (((le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)).trans
      ((hd β j hj).trans (mul_le_mul_of_nonneg_right hD' h₁.le)))
  rcases le_total (i+7) j with hi|hi
  · obtain ⟨u,v,hu,hv,hl⟩ := hw β j (by omega) hr
    have ht := triangle hν hZ hK (hz β _ _) (hk β j (by omega) hr) hi hu hv hl
    have ha' := (div_le_iff₀' ha).mp (show 2*Z*K/a ≤ Q from le_max_left ..)
    apply le_of_mul_le_mul_left _ ha
    linarith only [ht,mul_le_mul_of_nonneg_right ha' (mul_nonneg h₂.le h₁.le)]
  exact aux ((hν.magnetic_order.antitone (Nat.pow_le_pow_right (by decide)
    (by omega : j-7 ≤ i))).trans ((hm β j (by omega) hr).trans
    (mul_le_mul_of_nonneg_right hM' h₁.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
