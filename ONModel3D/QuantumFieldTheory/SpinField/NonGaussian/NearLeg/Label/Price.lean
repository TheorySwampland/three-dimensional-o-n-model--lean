module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Location

/-! Give the one remote endpoint price W/√g(r). Its transfer between
copies therefore costs W once, independent of the recursion depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory Mirror Bridge Bridge.Arm Dipole
open Qualification (amplitude)
open Dipole.Label (atSites doubles Far)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : Set Site} {a b x y : Site} {r d M : ℕ} {B W δ : ℝ}

def rate (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) := Real.sqrt (Threshold.axial ν r)

def fee (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (b : Site) (W : ℝ)
    (z : Site) := if z = b then W / rate ν r else rate ν r

theorem rate_pos (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) : 0 < rate ν r :=
  Real.sqrt_pos_of_pos (Threshold.axial_pos hν _)

theorem rate_sq (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    rate ν r ^ 2 = Threshold.axial ν r := Real.sq_sqrt (Threshold.axial_nonneg hν _)

private theorem single_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (x z t : Site) :
    value ν [x] [] [] [z,t] = fourPoint ν x x z t := by
  simp only [value,atSites,doubles,labels_cons,labels_nil,mul_one,div_one,sq]
  rfl

private theorem pair_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y i j : Site) :
    value ν [x] [y] [i] [j] = mixed ν x y i j := by
  simp only [value,atSites,doubles,labels_cons,labels_nil,mul_one,div_pow,mul_div_assoc]
  rfl

namespace Location

variable (h : Location S a b d r)

theorem fee_pair (hν : IsFreeBoundaryState betaChi ν)
    (hg : ∀ z ∈ localSites S a r, twoPoint ν (b-z) ≤ W)
    (x : Site) (hx : x ∈ h.domain.sites) (y : Site) (hy : y ∈ h.domain.sites) (hne : x ≠ y) :
    twoPoint ν (x-y) ≤ fee ν r b W x * fee ν r b W y := by
  have hp := rate_pos hν r
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hne rfl).elim
  · rw [fee,fee,ite_eq_left rfl,ite_eq_right hne.symm,div_mul_cancel₀ _ hp.ne']
    exact hg _ hy
  · rw [fee,fee,ite_eq_right hne,ite_eq_left rfl,mul_div_cancel₀ _ hp.ne',← neg_sub,
      Threshold.twoPoint_neg hν]
    exact hg _ hx
  · rw [fee,fee,ite_eq_right (h.not_far hx),ite_eq_right (h.not_far hy),← sq,rate_sq hν]
    exact magnetic hν (h.separated hx hy hne)

theorem fee_single (hν : IsFreeBoundaryState betaChi ν) (hb : amplitude ν (r/4) ≤ B)
    (hw : 0 ≤ W) (hx : x ∈ S) (t : Fin 3)
    (hf : fourPoint ν x x b (tip r t x) ≤ B * W)
    (z : Site) (hz : z ∈ h.domain.sites) (hne : z ≠ x) :
    value ν [x] [] [] [z,tip r t x] ≤ 9 * B * fee ν r b W z * rate ν r := by
  have hp := rate_pos hν r
  have hB := (Qualification.amplitude_pos hν _).le.trans hb
  rw [single_eq]
  rcases hz with rfl | hz
  · rw [fee,ite_eq_left rfl,mul_assoc (9*B),div_mul_cancel₀ _ hp.ne']
    linarith only [hf,mul_nonneg hB hw]
  · have hu := h.separated hz (show x ∈ localSites S a r from .inr ⟨x,hx,.inl rfl⟩) hne
    have hv : Far r (tip r t x) x := (tip_dist ..).ge
    rw [fee,ite_eq_right (h.not_far hz),mul_assoc (9*B),← sq,rate_sq hν]
    exact (local_upper hν hu hv).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hb,hB]) (Threshold.axial_nonneg hν _))

include h in
theorem choose_direction (hν : IsFreeBoundaryState betaChi ν)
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
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Threshold.axial_nonneg hν _))
    have hp := Qualification.amplitude_pos hν (r/4)
    linarith only [pow_le_pow_left₀ hp.le hb 2,sq_nonneg B]
  exact ⟨0,fun y hy => (he ⟨y,hy⟩).elim⟩

theorem estimate (hν : IsFreeBoundaryState betaChi ν)
    (hb : amplitude ν (r/4) ≤ B) (hw : 0 ≤ W)
    (hg : ∀ z ∈ localSites S a r, twoPoint ν (b-z) ≤ W)
    (hf : ∀ x ∈ S, ∀ t, fourPoint ν x x b (tip r t x) ≤ B * W)
    (hd : δ ≤ 1) (ha : Threshold.axial ν d ≤ δ * Threshold.axial ν r)
    (hl : ∀ {D f A}, Small ν D f A δ →
      ∀ x Y, (x::Y).Nodup → (∀ z ∈ x::Y, z ∈ D.centers) → Y.length ≤ M →
        A^(Y.length+1)/2 ≤ pad ν f x Y) :
    Estimate ν h.domain (fee ν r b W) (rate ν r) (9*B) M := by
  have hp := rate_pos hν r
  have hB := (Qualification.amplitude_pos hν _).le.trans hb
  refine ⟨hp,by positivity,?_,?_,h.fee_pair hν hg,?_⟩
  · intro z; unfold fee; split <;> positivity
  · intro x hx z hz
    exact ite_eq_right (h.not_far (.inr ⟨x,hx,hz⟩))
  intro x Y hn hs hm
  obtain ⟨t,ht⟩ := h.choose_direction hν hb x Y hn hs
  refine ⟨tip r t,h.choice t,?_,h.fee_single hν hb hw (hs _ List.mem_cons_self) t
    (hf _ (hs _ List.mem_cons_self) t),ht⟩
  rw [rate_sq hν]
  exact hl (h.small_dipoles hν hd ha t) x Y hn hs (by omega)

end Location
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
end
