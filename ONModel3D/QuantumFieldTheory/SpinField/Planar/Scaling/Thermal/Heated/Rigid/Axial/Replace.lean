module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Value

/-! Apply the centered pulse comparison at a fixed inner wall.
The error is priced at the radius of observation. -/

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


open Dose.Scalar (remove)
open Substitute (test)

theorem wall (m : Scale ν S hS p Q) (he : Dose.Budget.Eliminates ν) :
    ∃ A > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w : ℕ → ℕ,
      Tendsto (fun n => (pitch (w n):ℝ)/m.u n) atTop (𝓝 t) →
      ∀ᶠ n in atTop, pitch (w n) ≤ m.u n/64 ∧ ∃ a : ℝ, |a| ≤ A ∧ high (m.β n) 128
        (remove (m.law n) a (test ν S p (m.law n) (w n))) (m.u n/64) ≤ ε * Unit.p ν (m.u n) := by
  obtain ⟨A,hA,h⟩ := Substitute.replace m.base he
  obtain ⟨b,C,hb,_,hc,hj⟩ := Heated.Insertion.unit_ratio m.base.free m.base.nonzero m.base.recovers
  have hC := zero_lt_one.trans_le hc
  refine ⟨A,hA,fun ε hε => ?_⟩
  have hB : 0 < C * 128^b := by positivity
  obtain ⟨δ,hδ,hk⟩ := h (ε / (C * 128^b)) (by positivity)
  have hδ' : (0:ℝ) < min δ 1 / 128 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ'] with t ht k hv
  have hp := (hv.pos_mul_atTop ht.1 (tendsto_natCast_atTop_atTop.comp m.late))
  have hp' : Tendsto (fun i => pitch (k i)) atTop atTop := by
    have h₀ : Tendsto (fun i => (pitch (k i):ℝ)) atTop atTop :=
      hp.congr fun i => div_mul_cancel₀ _ (Nat.cast_pos.mpr (m.pos i)).ne'
    exact (tendsto_natCast_atTop_iff (R := ℝ)).mp h₀
  have hlate : Tendsto k atTop atTop := tendsto_atTop.mpr fun b =>
    (hp'.eventually_ge_atTop (pitch b)).mono fun i hi => by unfold pitch at hi; omega
  have hn := hv.mul m.small
  rw [mul_zero] at hn
  filter_upwards [m.rows,Substitute.comparison ht.1 hδ hv A,hlate.eventually hk,
    hv.eventually_le_const ht.2,hn.eventually_le_const zero_lt_one,
    m.late.eventually_ge_atTop 128] with i hr hc hi hd hsmall hu
  have hi' : (0:ℝ) < m.u i := Nat.cast_pos.mpr (m.pos _)
  have hn' : (0:ℝ) < m.n i := Nat.cast_pos.mpr (m.heat _)
  rw [div_mul_div_cancel₀ hi'.ne',div_le_one hn'] at hsmall
  let R := m.u i/64
  have hR : 0 < R := by unfold R; omega
  have hR' : R ≤ m.u i := Nat.div_le_self _ _
  have hR₀ : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hR₁ : (m.u i:ℝ) ≤ 128*R := by exact_mod_cast (show m.u i ≤ 128*R by unfold R; omega)
  have hs : (pitch (k i):ℝ) ≤ min δ 1 * R := by
    refine ((div_le_iff₀ hi').mp hd).trans ?_
    refine (mul_le_mul_of_nonneg_left hR₁ hδ'.le).trans_eq ?_
    ring
  have hs₁ : pitch (k i) ≤ R := Nat.cast_le.mp (hs.trans (mul_le_of_le_one_left hR₀.le
    (min_le_right ..)))
  have hs₂ := hs.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hR₀.le)
  obtain ⟨a,ha,hm⟩ := hi R (m.n i) (Nat.cast_le.mp hsmall) hs₂ _ hr
    (fun a ha s hs ht => (hc a ha s hs (ht.trans hR')).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Unit.p_antitone m.base.free hR') hδ.le)))
  refine ⟨hs₁,a,ha,hm.trans ?_⟩
  have hb' := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ m.u i/R)
    ((div_le_iff₀ hR₀).mpr hR₁) (zero_le_one.trans hb.le)
  have hprice := (hj R _ hR hR').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb' hC.le) (Unit.p_nonneg ..))
  refine (mul_le_mul_of_nonneg_left hprice (by positivity : 0 ≤ ε / (C*128^b))).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hB.ne']

theorem pitch_limit (m : Scale ν S hS p Q) (ht : 0 < t) :
    ∃ w : ℕ → ℕ, Tendsto (fun n => (pitch (w n):ℝ)/m.u n) atTop (𝓝 t) := by
  have hu := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp m.late
  have ha := half_pos ht
  have h := (tendsto_nat_floor_div_atTop.comp (hu.const_mul_atTop ha)).mul_const t
  have h' := h.add hu.inv_tendsto_atTop
  rw [one_mul,add_zero] at h'
  refine ⟨fun n => ⌊t/2 * m.u n⌋₊,h'.congr ?_⟩
  intro n
  change (⌊t/2 * m.u n⌋₊:ℝ) / (t/2 * m.u n) * t + (m.u n:ℝ)⁻¹ = _
  simp only [pitch,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hp : (0:ℝ) < m.u n := Nat.cast_pos.mpr (m.pos n)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
