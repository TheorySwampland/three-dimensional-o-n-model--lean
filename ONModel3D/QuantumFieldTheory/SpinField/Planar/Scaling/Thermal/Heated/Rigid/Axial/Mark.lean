module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Replace

/-! If both a bare spin and its product with a centered bond read
zero, the corresponding matrix element of the leading thermal
state vanishes. No division by a bond coefficient is needed. -/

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


open Stress.Fixed
open Heated.Insertion (centered centered_continuous centered_depends)
open Substitute (test test_continuous test_depends)

def marked (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    (u : ℕ → Site) (l : ℕ → Observable → ℝ) (n : ℕ) :=
  l n (poleTest m r u n * centered (m.law n) 0) / Unit.p ν (m.u n)

private theorem value_bound {x y a A B ε R : ℝ}
    (hR : 0 < R) (ha : |a| ≤ A) (hy : |y/R| ≤ ε) (hx : |x-a*y| ≤ B*(ε*R)) :
    |x/R| ≤ (B+A)*ε := by
  rw [abs_div,abs_of_pos hR,div_le_iff₀ hR] at hy ⊢
  have hb := mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg a).trans ha)
  obtain ⟨ht,hu⟩ := abs_le.mp hx
  rw [abs_le]
  have hh : |a*y| ≤ A*(ε*R) := by rw [abs_mul]; exact hb
  constructor <;> linarith only [ht,hu,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem Data.mark_zero (D : Data r e i) (he : Dose.Budget.Eliminates ν)
    (hW : (W : Filter ℕ) ≤ atTop) {y : Magnetic r.K Δ} (hl : m.Represents r l W y)
    (hb : ∃ N > (0:ℝ), ∀ᶠ n in (W : Filter ℕ), Reader (m.β n) (2*m.u n) (l n) ∧
      Strong (m.β n) 128 (l n) (2*m.u n) N)
    (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i)))
    (hz : ∀ᶠ n in (W : Filter ℕ), l n (poleTest m r u n) = 0)
    (hm : Tendsto (marked m r u l) W (𝓝 0)) :
    ⟪y,prepare r.K Δ e i D.ground⟫_ℝ = 0 := by
  obtain ⟨C,hC,h⟩ := pole_bound r hu
  obtain ⟨A,hA,ha⟩ := wall m he
  obtain ⟨N,hN,hb⟩ := hb
  let M := |Buffer.mass Δ (site i)*shrink^e/2| * |r.unit.val^2|
  let B := C*N+A
  have ht : Tendsto (fun s => shrink*s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul shrink)
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos shrink_pos hs
  suffices H : ∀ ε > (0:ℝ),
      |Insert.unit Δ e * ⟪y,prepare r.K Δ e i D.ground⟫_ℝ| ≤ M*(B*ε) by
    have h₀ : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have h₁ := ge_of_tendsto ((h₀.const_mul B).const_mul M)
      (show ∀ᶠ ε in 𝓝[>] (0:ℝ), _ from
        (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun ε hε => H ε hε)
    rw [mul_zero,mul_zero,abs_nonpos_iff,mul_eq_zero] at h₁
    exact h₁.resolve_left (Insert.unit_pos ..).ne'
  intro ε hε
  refine le_of_tendsto (D.ray_limit y).abs ?_
  filter_upwards [ht.eventually (ha ε hε),Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with s hsmall hs
  obtain ⟨w,hw⟩ := pitch_limit m (mul_pos shrink_pos hs.1)
  have hv := D.value_limit hW hl (hb.mono fun _ h => h.1) hu hz hs.1 hs.2 hw
  refine le_of_tendsto hv.abs ?_
  have ht' := hm.abs
  rw [abs_zero] at ht'
  filter_upwards [(hsmall w hw).filter_mono hW,h.filter_mono hW,hb,
    ht'.eventually_le_const hε] with n hn hn' hb' hm'
  obtain ⟨hw',a,ha',hres⟩ := hn
  have hc := test_continuous ν S p (m.law n) (w n)
  have hd := centered_continuous (m.law n) 0
  let Y := centered (m.law n) 0
  let X := test ν S p (m.law n) (w n)
  have hdep : DependsOn (X - a • Y) (box (m.u n/64) : Set Site) := by
    have h₁ := dependsOn_box_mono ((Nat.div_le_self _ 2).trans hw')
      (test_depends ν S p (m.law n) (w n))
    have h₂ := dependsOn_box_mono ((Substitute.pitch_pos _).trans_le hw')
      (centered_depends (m.law n) 0)
    intro σ τ hστ
    simp only [X,Y,Pi.sub_apply,Pi.smul_apply,h₁ hστ,h₂ hστ]
  have hh := (hn' (l n) N hN.le hb'.1 hb'.2 _ (hc.sub (hd.const_smul a)) hdep).trans
    (mul_le_mul_of_nonneg_left hres (mul_pos hC hN).le)
  have h₀ := pole_continuous m r u n
  erw [mul_sub,show poleTest m r u n * a • Y = a • (poleTest m r u n * Y) from mul_smul_comm ..,hb'.1.sub (h₀.mul hc) ((h₀.mul hd).const_smul a),
    hb'.1.smul _ _ (h₀.mul hd)] at hh
  rw [value,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (value_bound (Unit.p_pos m.base.free _) ha' hm' hh)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
