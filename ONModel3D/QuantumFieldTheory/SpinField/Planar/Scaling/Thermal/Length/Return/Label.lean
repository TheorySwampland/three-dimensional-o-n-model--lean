module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Transverse
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Price

/-! One location controls the two ordinary legs, the auxiliary
dipoles and the transverse terminal pair, at the current temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open MeasureTheory NonGaussian Bridge Dipole
open NearLeg.Label (fee rate value Location Estimate pad Small localSites zone single_eq pair_eq)
open NearLeg.Mirror (tip tip_dist)
open Qualification (amplitude)
open Dipole.Label (Far)
open Collision (State)

variable {ν : State} {S : Set Site} {a b x y : Site} {r d M : ℕ} {B W δ : ℝ}

theorem rate_pos (hν : Active ν) (r : ℕ) : 0 < rate ν r :=
  Real.sqrt_pos_of_pos (hν.axial_pos _)

theorem rate_sq (hν : Active ν) (r : ℕ) :
    rate ν r ^ 2 = Threshold.axial ν r := Real.sq_sqrt (hν.axial_nonneg _)

variable (h : Location S a b d r)

theorem small_dipoles {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : Active ν) {δ : ℝ} (hd : δ ≤ 1)
    (ha : Threshold.axial ν d ≤ δ * Threshold.axial ν r) (t : Fin 3) :
    Small ν h.domain (tip r t) (Threshold.axial ν r) δ :=
  ⟨h.choice t,hν.axial_pos _,hd,fun x _ => tip_axial hν r t x,
    fun x hx y hy he _ _ hu hv =>
      (magnetic hν (zone.cross hu hv (h.spread x hx y hy he))).trans ha⟩

theorem fee_pair (hν : Active ν)
    (hg : ∀ z ∈ localSites S a r, twoPoint ν (b-z) ≤ W)
    (x : Site) (hx : x ∈ h.domain.sites) (y : Site) (hy : y ∈ h.domain.sites) (hne : x ≠ y) :
    twoPoint ν (x-y) ≤ fee ν r b W x * fee ν r b W y := by
  have hp := rate_pos hν r
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hne rfl).elim
  · rw [fee,fee,ite_eq_left rfl,ite_eq_right hne.symm,div_mul_cancel₀ _ hp.ne']
    exact hg _ hy
  · rw [fee,fee,ite_eq_right hne,ite_eq_left rfl,mul_div_cancel₀ _ hp.ne',← neg_sub,
      hν.twoPoint_neg]
    exact hg _ hx
  · rw [fee,fee,ite_eq_right (h.not_far hx),ite_eq_right (h.not_far hy),← sq,rate_sq hν]
    exact magnetic hν (h.separated hx hy hne)

theorem fee_single (hν : Active ν) (hb : amplitude ν (r/4) ≤ B)
    (hw : 0 ≤ W) (hx : x ∈ S) (t : Fin 3)
    (hf : fourPoint ν x x b (tip r t x) ≤ B * W)
    (z : Site) (hz : z ∈ h.domain.sites) (hne : z ≠ x) :
    value ν [x] [] [] [z,tip r t x] ≤ 9 * B * fee ν r b W z * rate ν r := by
  have hp := rate_pos hν r
  have hB := (hν.amplitude_pos _).le.trans hb
  rw [single_eq]
  rcases hz with rfl | hz
  · rw [fee,ite_eq_left rfl,mul_assoc (9*B),div_mul_cancel₀ _ hp.ne']
    linarith only [hf,mul_nonneg hB hw]
  · have hu := h.separated hz (show x ∈ localSites S a r from .inr ⟨x,hx,.inl rfl⟩) hne
    have hv : Far r (tip r t x) x := (tip_dist ..).ge
    rw [fee,ite_eq_right (h.not_far hz),mul_assoc (9*B),← sq,rate_sq hν]
    exact (local_upper hν hu hv).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hb,hB]) (hν.axial_nonneg _))

include h in
theorem choose_direction (hν : Active ν)
    (hb : amplitude ν (r/4) ≤ B) (x : Site) (Y : List Site)
    (hn : (x::Y).Nodup) (hs : ∀ z ∈ x::Y, z ∈ S) :
    ∃ t : Fin 3, ∀ y, Y = [y] →
      value ν [x] [y] [tip r t y] [tip r t x] ≤ (9*B)^2 * rate ν r ^ 2 := by
  by_cases he : ∃ y, Y = [y]
  · obtain ⟨y,rfl⟩ := he
    have hf := h.spread x (hs x (by simp)) y (hs y (by simp)) (by simpa using hn)
    obtain ⟨t,ht⟩ := transverse hν (hf.mono (by omega : r ≤ d+2*r))
    refine ⟨t,fun z hz => ?_⟩
    obtain rfl := List.cons.inj hz |>.1
    rw [pair_eq,rate_sq hν]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (hν.axial_nonneg _))
    have hp := hν.amplitude_pos (r/4)
    linarith only [pow_le_pow_left₀ hp.le hb 2,sq_nonneg B]
  exact ⟨0,fun y hy => (he ⟨y,hy⟩).elim⟩

theorem estimate (hν : Active ν)
    (hb : amplitude ν (r/4) ≤ B) (hw : 0 ≤ W)
    (hg : ∀ z ∈ localSites S a r, twoPoint ν (b-z) ≤ W)
    (hf : ∀ x ∈ S, ∀ t, fourPoint ν x x b (tip r t x) ≤ B * W)
    (hd : δ ≤ 1) (ha : Threshold.axial ν d ≤ δ * Threshold.axial ν r)
    (hl : ∀ {D f A}, Small ν D f A δ →
      ∀ x Y, (x::Y).Nodup → (∀ z ∈ x::Y, z ∈ D.centers) → Y.length ≤ M →
        A^(Y.length+1)/2 ≤ pad ν f x Y) :
    Estimate ν h.domain (fee ν r b W) (rate ν r) (9*B) M := by
  have hp := rate_pos hν r
  have hB := (hν.amplitude_pos _).le.trans hb
  refine ⟨hp,by positivity,?_,?_,fee_pair h hν hg,?_⟩
  · intro z; unfold fee; split <;> positivity
  · intro x hx z hz
    exact ite_eq_right (h.not_far (.inr ⟨x,hx,hz⟩))
  intro x Y hn hs hm
  obtain ⟨t,ht⟩ := choose_direction h hν hb x Y hn hs
  refine ⟨tip r t,h.choice t,?_,fee_single h hν hb hw (hs _ List.mem_cons_self) t
    (hf _ (hs _ List.mem_cons_self) t),ht⟩
  rw [rate_sq hν]
  exact hl (small_dipoles h hν hd ha t) x Y hn hs (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
