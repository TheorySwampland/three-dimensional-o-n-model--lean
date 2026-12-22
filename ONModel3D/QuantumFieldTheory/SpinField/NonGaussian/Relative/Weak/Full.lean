module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Layout

/-! Use the separated multipole bound at a fixed axial spacing.
The same spacing pays for the auxiliary dipoles on both copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)
open MeasureTheory NearLeg NearLeg.Mirror
open NearLeg.Label (Location Layout zone localSites far_ne)
open Dipole.Label (Far)
open Encounter

open NearLeg.Label (rate rate_pos rate_sq fee Level)
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m D r : ℕ} {C V : ℝ}

def Full (ν : ProbabilityMeasure (SpinConfiguration 2)) (m D : ℕ) (C : ℝ) : Prop :=
  ∀ (r : ℕ) {S a b} (g : Location S a b (D*r) r) {V : ℝ},
    Far r b a →
    72 * amplitude ν (r/4) ≤ V →
      Level ν g.domain (fun _ => rate ν r) V m 2 C

theorem full (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧
      (∀ r : ℕ, 0 < r → Threshold.axial ν (D*r) ≤ small m * Threshold.axial ν r) ∧
      Full ν m D C := by
  obtain ⟨C,hC,hh⟩ := NearLeg.Label.uniform m 2
  obtain ⟨δ,hδ,h₁,hl⟩ := NearLeg.Label.pad_lower hν m
  let η := min δ (small m)
  have he : 0 < η := lt_min hδ (small_pos m)
  obtain ⟨D,hD,hd⟩ := Qualification.fixed_axial_drop hν (inv_pos.mpr he)
  have drop (r : ℕ) (hr : 0 < r) :
      Threshold.axial ν (D*r) ≤ η * Threshold.axial ν r := (inv_mul_le_iff₀ he).mp (hd r hr)
  refine ⟨D,C,hD,hC,fun r hr => (drop _ hr).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Threshold.axial_nonneg hν r)),?_⟩
  intro r S a b g V hba hv
  have ha : 0 ≤ amplitude ν (r/4) := (Qualification.amplitude_pos hν _).le
  have hw := Threshold.axial_pos hν r
  have hf (x : Site) (hx : x ∈ S) := g.right _ hx
  have hpair (z : Site) (hz : z ∈ localSites S a r) :
      twoPoint ν (b-z) ≤ Threshold.axial ν r := by
    rcases hz with rfl|⟨x,hx,hz'⟩
    · exact magnetic hν hba
    exact magnetic hν (hz'.boundary (hf x hx))
  have hh' := g.estimate hν (B := V/9) (by linarith) hw.le hpair
    (fun x hx y => (local_upper hν ((hf x hx).mono (by omega))
      (show Far r (tip r y x) x from (tip_dist ..).ge)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hw.le))
    h₁ ((drop _ g.pos).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hw.le)) hl
  have heq : fee ν r b (Threshold.axial ν r) = fun _ => rate ν r := by
    funext x
    unfold fee
    split
    · rw [← rate_sq hν, sq, mul_div_cancel_right₀ _ (rate_pos hν r).ne']
    rfl
  rw [heq,show 9*(V/9) = V by ring] at hh'
  exact hh hν hh' le_rfl

open NearLeg.Label (Bound value price_cons price_nil)
open Dipole.Label (atSites doubles)

variable {X Y : List Site} {x t a : Site}

theorem Full.auxiliary (h : Full ν m D C) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length + Y.length = m) (hb : X.length = Y.length+1)
    (hv : 72 * amplitude ν (r/4) ≤ V) (hx : x ∈ X) (ha : Offset r x a) :
    Dipole.corr ν (source X Y a t) ≤ C * V^m * Threshold.axial ν r := by
  have he := s.location (List.mem_append_left _ hx) (.inr ha)
  have hs := h r he (s.leg (List.mem_append_left _ hx) ha.dist.le) hv
    X Y [] [a,t] hm.le le_rfl (s.exchanged hx ha) (by simp [hb]; omega)
  simp only [Bound,value,atSites,doubles,labels_cons,labels_nil,mul_one,NearLeg.Label.cost,
    hm,price_cons,price_nil] at hs
  rw [← rate_sq hν,sq]
  exact hs.trans_eq (by ring)

theorem Full.center (h : Full ν m D C) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length + Y.length = m) (hb : X.length = Y.length+1)
    (hv : 72 * amplitude ν (r/4) ≤ V) (hx : x ∈ X) :
    Dipole.corr ν (source X Y x t) ≤ C * V^(m-1) * Threshold.axial ν r := by
  obtain ⟨T,hT⟩ := remove hx
  have he := s.location (List.mem_append_left _ hx) (.inl (rfl : x = x))
  have hl := hT.length_eq
  rw [List.length_cons] at hl
  have hn : T.length + Y.length = m-1 := by omega
  have hs := h r he ((s.last _ (List.mem_append_left _ hx)).mono (by omega)) hv
    T Y [x] [t] (by omega) le_rfl (s.demoted hT) (by simp; omega)
  simp only [Bound,value,atSites,doubles,labels_cons,labels_nil,mul_one,NearLeg.Label.cost,
    hn,price_cons,price_nil] at hs
  rw [← rate_sq hν,sq]
  refine le_trans (le_of_eq ?_) (hs.trans_eq (by ring))
  rw [source,label_remove hT]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div,ofMul_pow]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
