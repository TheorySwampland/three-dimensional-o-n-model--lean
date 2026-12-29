module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Panel
import Mathlib.Tactic.Positivity

/-! Identify the primary axial chart with the positive, filtered joint spectral integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

open Set Filter MeasureTheory
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)

variable {ν : Grid.Law} {t j : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : Spectrum.Layer ν t H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] {A B : List Spectrum.Letter} {e d : Bool} {R s : ℝ}

variable (J : Spectrum.Joint L K)

theorem low_mul (f : C(J.band R,ℂ)) (g : C(K,ℂ)) :
    J.repLow R f * J.rep g = J.repLow R (f * g.restrict (J.band R)) := by
  have hp : J.repLow R f * J.P R = J.repLow R f := by rw [← J.rep_one,← map_mul,mul_one]
  have he : J.rep g * J.P R = J.repLow R (g.restrict (J.band R)) :=
    (Spectrum.Region.restrict_eq J.rep (J.band_closed R) (fun _ => rfl)).symm
  calc
    _ = J.repLow R f * J.P R * J.rep g := by rw [hp]
    _ = J.repLow R f * (J.rep g * J.P R) := by
      rw [mul_assoc,Spectrum.Joint.P,Spectrum.Region.commute]
    _ = _ := by rw [he,map_mul]

theorem primary_chart (hR : 1 ≤ R) (hj : J.Axial j) (h2 : J.Axial 2)
    (w : Spectrum.HalfWord t) (k : ℝ) (N : ℕ) (z v : ℂ) :
    (primary L w).chart J hR hj h2 k N z v =
      inner ℂ (L.V w) (J.repLow R (retained (J.modes hR hj h2) k N z v) (L.V w)) := by
  let D := J.modes hR hj h2
  change inner ℂ (L.V w) (J.repLow R (symbol D 0 N z v)
    (J.rep (lift J 2 (gate k)) (L.V w))) = _
  have he : symbol D 0 N z v * (lift J 2 (gate k)).restrict (J.band R) =
      retained D k N z v := by
    apply ContinuousMap.ext
    intro u
    change symbol D 0 N z v u * gate k (J.chi (Spectrum.along 2 1) u).re =
      (screen D k u:ℂ) * symbol D 0 N z v u
    rw [mul_comm,gate_unit k (J.chi_norm _ _)]
    rfl
  rw [← mul_apply_eq_comp,low_mul,he]

theorem primary_bound (hR : 1 ≤ R) (hj : J.Axial j) (h2 : J.Axial 2)
    (hs : 1+3*R^(-(1/2:ℝ)) ≤ s) {ε : ℝ} (he : ε < 1)
    (w : Spectrum.HalfWord t) (k : ℝ) {C : ℝ} (hC : 0 < C)
    (hb : (primary L w).budget ≤ C) (N : ℕ) {z v : ℂ}
    (h : (1-ε)*s ≤ z.re - s*|v.im|) :
    ‖(primary L w).scaled J hR hj h2 k C N z v‖ ≤ Real.exp (-(N:ℝ)*((1-ε)*k)) := by
  rw [Panel.scaled,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,div_le_iff₀ hC,
    mul_comm _ C,primary_chart]
  have hh : ‖L.V w‖ * ‖L.V w‖ ≤ C := by
    simpa only [Panel.budget,primary,Nat.cast_zero,Real.exp_zero,mul_one] using hb
  exact (operator_bound _ _ ((NonUnitalStarAlgHom.norm_apply_le _ _).trans
    (retained_bound _ hR hs he k N h))).trans
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
