module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Symmetry

/-! The scale comparison of a record is made with the actual level
of the thermal row. On the tangent sequence this gives the exact
power of the magnetic dimension and the order of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


open Length.Weak (level level_pos level_sq)
open Truncate.Probe (spin spin_continuous Small Spaced)
variable {v a : ℕ → ℕ} {δ ε N γ : ℝ} {d : ℕ}

structure Growth (a : ℕ → ℕ) (β : ℕ → ℝ) (l : ℕ → Observable → ℝ) (γ : ℝ) : Prop where
  reader : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop, Reader (β n) (k*a n) (l n)
  bound : ∃ C > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop,
    Strong (β n) 128 (l n) (k*a n) (C*(k:ℝ)^γ*(level (β n) (a n) / level (β n) (k*a n)))

theorem fraction (hu : ∀ n, m.u n = 64*a n) (k : ℕ) :
    Tendsto (fun n => ((k*a n:ℕ):ℝ)/m.u n) atTop (𝓝 ((k:ℝ)/64)) := by
  refine tendsto_const_nhds.congr fun n => ?_
  rw [eq_div_iff (Nat.cast_pos.mpr (m.pos _)).ne',hu]
  push_cast
  ring

theorem level_ratio (r : Bond.Radial Q Δ μ) (hu : ∀ n, m.u n = 64*a n)
    (hm : Tendsto (fun n => (a n:ℝ) * Thermal.m (m.β n)) atTop (𝓝 0)) :
    ∃ B > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop,
      level (m.β n) (a n) / level (m.β n) (k*a n) ≤ B*(k:ℝ)^Δ := by
  have hm' : Tendsto (fun n => (m.u n:ℝ)*Thermal.m (m.β n)) atTop (𝓝 0) := by
    have hh := hm.const_mul 64
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    rw [hu,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  obtain ⟨B,hB,hb⟩ := level_upper m r hm'
  obtain ⟨c,hc,hl⟩ := level_lower m r
  refine ⟨B/c,by positivity,fun k hk => ?_⟩
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have h₁ := hb (by norm_num) (fraction hu 1)
  simp only [Nat.cast_one,one_mul] at h₁
  filter_upwards [h₁,hl (by positivity) (fraction hu k),m.rows] with n h₁ h₂ hr
  have ha : 0 < a n := by have h := m.pos n; rw [hu] at h; omega
  have ht := level_pos (Length.in_band hr.band) (Nat.mul_pos hk ha)
  have hm := unit_pos m r n
  have hs : (k:ℝ)/64 = k*(1/64:ℝ) := by ring
  rw [hs,Real.mul_rpow hk'.le (by norm_num : (0:ℝ) ≤ 1/64)] at h₂
  rw [div_le_iff₀ ht,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (level_pos (Length.in_band hr.band) ha).le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (mul_pos (Real.rpow_pos_of_pos hk' Δ) ht).le
  exact h₃.trans (by linarith only [h₄])

theorem Growth.control (h : Growth a m.β l γ) (r : Bond.Radial Q Δ μ)
    (hu : ∀ n, m.u n = 64*a n)
    (hm : Tendsto (fun n => (a n:ℝ) * Thermal.m (m.β n)) atTop (𝓝 0)) :
    Control a m.β l (Δ+γ) := by
  obtain ⟨B,hB,hb⟩ := level_ratio r hu hm
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨h.reader,B*C,by positivity,fun k hk => ?_⟩
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  filter_upwards [hb k (by omega),hc k hk] with i hb' hi
  refine hi.weaken ((mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ C*(k:ℝ)^γ)).trans_eq ?_)
  rw [Real.rpow_add hk']
  ring

theorem at_pole (hu : ∀ n, m.u n = 64*a n)
    {z : ℕ → ℕ} (hz : ∀ n, 32*a n ≤ z n ∧ z n ≤ 32*a n+1) (i : Fin 3) :
    Tendsto (fun n => m.atSite n (Pi.single i (z n:ℤ))) atTop (𝓝 (site i)) := by
  have hv : Tendsto (fun n => (z n:ℝ)/m.u n) atTop (𝓝 (1/2:ℝ)) := by
    have h := fraction hu 32
    rw [show ((32:ℕ):ℝ)/64 = 1/2 by norm_num] at h
    have h' := h.add (tendsto_natCast_atTop_atTop.comp m.late).inv_tendsto_atTop
    rw [add_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h h' (fun n => ?_) (fun n => ?_)
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hz n).1) (Nat.cast_nonneg _)
    change _ ≤ ((32*a n:ℕ):ℝ)/m.u n + (m.u n:ℝ)⁻¹
    rw [← one_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hz n).2) (Nat.cast_nonneg _)
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    simpa [Horizon.Scale.atSite,position,site,axis,reciprocal,inv_mul_eq_div] using hv
  simp only [Horizon.Scale.atSite,position,site,axis,Pi.smul_apply,smul_eq_mul,
    Pi.single_eq_of_ne hj,Int.cast_zero,mul_zero]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
