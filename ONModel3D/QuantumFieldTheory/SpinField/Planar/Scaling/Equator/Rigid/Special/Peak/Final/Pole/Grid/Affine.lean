module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Interpolation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass from compact Taylor estimates to one uniform affine bound on the full curvature interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {R s : ℝ}
open QFTInfra.Foundation (radius)
open Equator.Quiet.Sphere.Probe (transverse mean)


theorem affine (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {K : ℝ}
    (hK : 0 < K) :
    ∃ D > (0:ℝ), ∃ N : ℕ, ∃ x₀ ≥ (0:ℝ), ∀ {x t : ℝ}, x₀ ≤ x →
      N ≤ Equator.Quiet.Profile.width t →
      Equator.Quiet.Profile.Ready ν (exposure hν hS) K t (exp x) →
      ∀ {F : ℝ} (hF : 0 < F), exp x ≤ F →
      ∃ a b : ℝ, |a| ≤ D ∧ |b| ≤ D ∧ ∀ s ∈ Icc (exp (-x)) 1,
        |raw hν t hF s-(a+b*s)| ≤ D*s^(7/4:ℝ) := by
  obtain ⟨U,hU,N₁,hu⟩ := bounded hν
  obtain ⟨T,hT,R₀,_,N₂,ht⟩ := compact_bound hν
  obtain ⟨H,hH,n₀,N₃,hh⟩ := tail hν hS hK
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt R₀ (one_lt_two (α := ℝ))
  obtain ⟨D,hD,hd⟩ := Pole.interpolate (show 0 < max U (H+T) by positivity) (max m n₀)
  refine ⟨D,hD,max N₁ (max N₂ N₃),↑(max m n₀),Nat.cast_nonneg _,?_⟩
  intro x t hx hN hr F hF he
  obtain ⟨hN₁,hN'⟩ := max_le_iff.mp hN
  obtain ⟨hN₂,hN₃⟩ := max_le_iff.mp hN'
  obtain ⟨hf,hg⟩ := floor_window ((Nat.cast_nonneg _).trans hx)
  have hb (s : ℝ) : |raw hν t hF s| ≤ max U (H+T) :=
    (hu _ hN₁ hF s).trans (le_max_left ..)
  suffices hw : ∀ n ∈ Icc (max m n₀) ⌊x⌋₊, ∃ a b : ℝ,
      ∀ s ∈ Icc ((1/2:ℝ)^(80*n+160)) ((1/2:ℝ)^(80*n)),
        |raw hν t hF s-(a+b*s)| ≤ max U (H+T)*((2:ℝ)^n)^16*s^2 by
    obtain ⟨a,b,ha,hb',h⟩ := hd (Nat.le_floor hx) (fun s _ => hb s) hw
    exact ⟨a,b,ha,hb',fun s hs => h s ⟨hg.trans hs.1,hs.2⟩⟩
  intro n hn
  obtain ⟨hmn,hn₀⟩ := max_le_iff.mp hn.1
  have hR₀ := hm.le.trans (pow_le_pow_right₀ one_le_two hmn)
  have hR : 0 < (2:ℝ)^n := by positivity
  obtain ⟨a,b,h⟩ := ht t hN₂ hr.2 hR hR₀
  refine ⟨a,b,fun s hs => ?_⟩
  have hs₀ := lt_of_lt_of_le (by positivity) hs.1
  have hrn := (pow_le_pow_right₀ one_le_two hn.2).trans hf
  have hc := hh hN₃ hr hn₀ hrn hF (hrn.trans he) hs₀ hs.1 hs.2
  have hm' := h hs₀ (radius_power hs.2 (by decide))
  rw [raw,dite_eq_left hs₀]
  refine (abs_sub_le _ _ _).trans ((add_le_add hc hm').trans ?_)
  calc
    _ ≤ H*((2:ℝ)^n)^16*s^2 + T*((2:ℝ)^n)^16*s^2 :=
      add_le_add (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hH.le (one_le_pow₀ (one_le_pow₀ one_le_two))) (sq_nonneg _)) le_rfl
    _ = (H+T)*((2:ℝ)^n)^16*s^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      (by positivity)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
