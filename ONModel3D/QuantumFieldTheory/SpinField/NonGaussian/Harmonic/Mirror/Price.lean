module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Patch

/-! Price the two ordinary legs of the local reflected comparison by the same square root of the axial two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

open Dipole.Label (atSites doubles)
open Bridge.Arm (labels_cons labels_nil)
variable {S : Set Site}

theorem ordinary_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (x z t : Site) :
    value ν [x] [] [] [z,t] = fourPoint ν x x z t := by
  simp only [value,atSites,doubles,labels_cons,labels_nil,mul_one,div_one,sq]
  rfl

theorem mixed_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y i j : Site) :
    value ν [x] [y] [i] [j] = mixed ν x y i j := by
  simp only [value,atSites,doubles,labels_cons,labels_nil,mul_one,div_pow,mul_div_assoc]
  rfl

theorem Patch.estimate (h : Patch S d r) (hν : IsFreeBoundaryState betaChi ν)
    (hd : δ ≤ 1) (ha : axial ν d ≤ δ * axial ν r)
    (hl : ∀ {D f A}, Small ν D f A δ →
      ∀ x Y, (x::Y).Nodup → (∀ z ∈ x::Y, z ∈ D.centers) → Y.length ≤ 2 →
        A^(Y.length+1)/2 ≤ pad ν f x Y) :
    Estimate ν h.domain (fun _ => rate ν r) (rate ν r) (9*amplitude ν (r/4)) 2 := by
  have hp := rate_pos hν r
  have hb := amplitude_pos hν (r/4)
  have hc := axial_pos hν r
  refine ⟨hp,by positivity,fun _ => hp.le,fun _ _ _ _ => rfl,?_,?_⟩
  · intro x hx y hy hne
    rw [← sq,rate_sq hν]
    exact magnetic hν (h.separate hx hy hne)
  intro x Y hn hs hm
  have hx := hs x List.mem_cons_self
  have ht : ∃ t, ∀ y, Y = [y] → mixed ν x y (tip r t y) (tip r t x) ≤
      66 * amplitude ν (r/4)^2 * axial ν r := by
    by_cases he : ∃ y, Y = [y]
    · obtain ⟨y,rfl⟩ := he
      have hf := h.spread _ hx _ (hs y (by simp)) (by simpa using hn)
      obtain ⟨t,ht⟩ := transverse hν (hf.mono (by omega : r ≤ d+2*r))
      exact ⟨t,fun y he => (List.cons.inj he).1 ▸ ht⟩
    exact ⟨0,fun y hy => (he ⟨y,hy⟩).elim⟩
  obtain ⟨t,ht⟩ := ht
  refine ⟨tip r t,h.choice t,?_,?_,?_⟩
  · rw [rate_sq hν]
    exact hl (h.small_dipoles hν hd ha t) x Y hn hs (by omega)
  · intro z hz he
    rw [ordinary_eq,mul_assoc (9*_),← sq,rate_sq hν]
    refine (local_upper hν (h.separate hz (h.domain.contains hx) he)
      (show Far r (tip r t x) x from (tip_dist ..).ge)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) hc.le
  intro y hy
  rw [mixed_eq,rate_sq hν]
  exact (ht y hy).trans (by nlinarith only [mul_nonneg (sq_nonneg (amplitude ν (r/4))) hc.le])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
