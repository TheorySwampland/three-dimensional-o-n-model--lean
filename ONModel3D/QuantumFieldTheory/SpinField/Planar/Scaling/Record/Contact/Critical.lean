module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Small

/-! The interior meeting input is supplied by the sharp-box
deficit on the critical row alone. An upper bound for the critical
twist supplies that deficit from a superlinear ordinary history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Thermal.Length
open IntegerCharge.Growth.History (State)

variable {ν : State} {B : ℕ} {K p A ε : ℝ}

theorem interior_of_gap (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε)
    (hg : ∀ᶠ j in atTop, ε ≤ Charge.gap ν (2^j)) :
    ∃ (V : Annulus) (d : ℝ), 0 < d ∧ InteriorMass ν V d := by
  rw [free_unique hν free_at_chi] at hg ⊢
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hg
  obtain ⟨V,d,hj,_,hd,h⟩ := Newton.Small.fixed hε J
  let b : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  refine ⟨V,d,hd,fun j ht => ?_⟩
  refine ((h b j ht (hJ _ (hj.trans ht))).mono fun N hn => ?_).frequently
  exact (le_div_iff₀ (sq_pos_of_pos (Thermal.free_axial_pos betaChi_pos (2^j)))).mpr hn

theorem gap_of_twist (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 ≤ p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (ht : Current.BoundedTwist) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ε ≤ Charge.gap ν (2^j) := by
  obtain ⟨c,hc,h⟩ := Axis.density_lower hν hp hA hg 1
  rw [free_unique hν free_at_chi] at h ⊢
  obtain ⟨ε,he,hd⟩ := gap_of_axial ht hc
  let b : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  refine ⟨ε,he,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
    (eventually_ge_atTop 64)] with j hj
  have hh := h _ (show 1 ≤ 2^j by omega)
  rw [one_mul] at hh
  exact hd b _ hj hh

theorem bridge_of_gap (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε)
    (hg : ∀ᶠ j in atTop, ε ≤ Charge.gap ν (2^j))
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) :
    ∃ (V : Annulus) (d : ℝ), 20 ≤ V.a * 2^V.L ∧ 0 < d ∧
      InteriorMass ν V d ∧ Retain ν V B K := by
  obtain ⟨V,d,hd,h⟩ := interior_of_gap hν hε hg
  obtain ⟨W,hm,hs,hc⟩ := enlarge h B
  exact ⟨W,d,hm,hd,hc,retain hν hB hK.le hh hs⟩

/-- Absolute lower powers require no estimates on late returns or
on the two reverse pairings. -/
theorem absolute_of_twist (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (ht : Current.BoundedTwist) (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      c * (R : ℝ)^(3/2+δ) ≤ boxSum ν R ∧
      ∀ x ∈ box R, c * (R : ℝ)^(-3/2+δ) ≤ twoPoint ν x := by
  obtain ⟨ε,he,h⟩ := gap_of_twist hν hp.le hA hg ht
  obtain ⟨V,d,hm,hd,hc,hr⟩ := bridge_of_gap hν he h hB hK hh
  exact absolute hν hp hA hg hm hK hr hd hc.cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
