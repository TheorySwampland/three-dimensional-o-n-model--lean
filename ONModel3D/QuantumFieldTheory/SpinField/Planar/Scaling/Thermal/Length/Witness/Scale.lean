module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Absolute

/-! A large witness can only occur at a large scale. Both the
susceptibility divided by the radius and the radius itself must
diverge under the same sequence of choices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Arrival Critical Filter Packing StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {D A C : ℝ} {β : Band} {N i L : ℕ}

theorem invalid (w : Witness β A N L i) : ¬ Cost (in_band β.property) A N L i := by
  intro h
  have hu := h w.q w.z w.clear w.a w.b w.left w.right w.M w.nonneg w.bound
  have hd := density_pos (in_band β.property) i
  have hg : 0 < g β i := free_axial_pos (in_band β.property).1 _
  apply w.strict.not_ge
  apply le_of_mul_le_mul_right _ hg
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hu hd.le).trans_eq ?_)
  · ring
  · field_simp

theorem AtPeak.invalid (h : AtPeak β A C L i) :
    ∃ᶠ N in atTop, ¬ Cost (in_band β.property) A N L i :=
  h.2.mono fun _ hn => hn.1.elim fun w => w.invalid

theorem quotient_growth (hL : 4 ≤ L) :
    ∃ B > (0:ℝ), ∀ {β : Band} {A C : ℝ} {i : ℕ}, AtPeak β A C L i →
      A < B * Weak.quotient β (2^i) := by
  obtain ⟨B,hB,h⟩ := Packing.coarse
  refine ⟨B,hB,fun {β A C i} hh => ?_⟩
  obtain ⟨N,hN⟩ := hh.invalid.exists
  exact lt_of_not_ge fun hu => hN ((h β β.property N L hL i).mono hu)

theorem power_growth (hL : 4 ≤ L) :
    ∃ η > (0:ℝ), ∃ B > (0:ℝ), ∀ {β : Band} {A C : ℝ} {i : ℕ}, AtPeak β A C L i →
      A < B * ((2:ℝ)^i)^(1-η) := by
  obtain ⟨η,hη,B,hB,h⟩ := Packing.sublinear
  refine ⟨η,hη,B,hB,fun {β A C i} hh => ?_⟩
  obtain ⟨N,hN⟩ := hh.invalid.exists
  exact lt_of_not_ge fun hu => hN ((h β β.property N L hL i).mono hu)

variable {b : ℕ → Band} {u : ℕ → ℕ} {a : ℕ → ℝ}

theorem large_scale (hL : 4 ≤ L) (ha : Tendsto a atTop atTop)
    (hp : ∀ n, AtPeak (b n) (a n) C L (u n)) : Tendsto u atTop atTop := by
  obtain ⟨η,hη,B,hB,h⟩ := power_growth hL
  refine tendsto_atTop.mpr fun J => ?_
  filter_upwards [ha.eventually_gt_atTop (B * (2:ℝ)^J)] with n hn
  by_contra! hu
  have hm : ((2:ℝ)^(u n))^(1-η) ≤ (2:ℝ)^J :=
    (Real.rpow_le_self_of_one_le (one_le_pow₀ one_le_two)
      (sub_le_self _ hη.le)).trans (pow_le_pow_right₀ one_le_two hu.le)
  exact hn.not_ge ((h (hp n)).le.trans (mul_le_mul_of_nonneg_left hm hB.le))

theorem large_quotient (hL : 4 ≤ L) (ha : Tendsto a atTop atTop)
    (hp : ∀ n, AtPeak (b n) (a n) C L (u n)) :
    Tendsto (fun n => Weak.quotient (b n) (2^u n)) atTop atTop := by
  obtain ⟨B,hB,h⟩ := quotient_growth hL
  refine tendsto_atTop_mono (fun n => (div_le_iff₀' hB).mpr (h (hp n)).le)
    (ha.atTop_div_const hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
