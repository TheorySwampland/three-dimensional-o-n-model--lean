module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Drop

/-! Choose the spacing and level constant uniformly for the free row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label

open NonGaussian NonGaussian.Relative.Weak
open Length.Return (Active)
open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)
open MeasureTheory NearLeg NearLeg.Mirror
open NearLeg.Label (Location Layout zone localSites far_ne)
open Dipole.Label (Far)
open Encounter

open NearLeg.Label (rate fee Level)
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m D r : ℕ} {C V : ℝ}

theorem priced (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧ ∀ {ν}, Active ν →
      (∀ r : ℕ, 0 < r → Threshold.axial ν (D*r) ≤ small m * Threshold.axial ν r) ∧
      ∀ (r : ℕ) {S a b} (g : Location S a b (D*r) r) {V W : ℝ},
        Threshold.axial ν r ≤ W → twoPoint ν (b-a) ≤ W →
        72 * amplitude ν (r/4) ≤ V →
          Level ν g.domain (NearLeg.Label.fee ν r b W) V m 2 C := by
  obtain ⟨C,hC,hh⟩ := Length.Return.Label.uniform m 2
  obtain ⟨δ,hδ,h₁,hl⟩ := Length.Return.Label.pad_lower m
  let η := min δ (small m)
  have he : 0 < η := lt_min hδ (small_pos m)
  obtain ⟨D,hD,hd⟩ := Length.Ratio.Window.drop (inv_pos.mpr he)
  refine ⟨D,C,hD,hC,?_⟩
  intro ν hν
  have drop (r : ℕ) (hr : 0 < r) :
      Threshold.axial ν (D*r) ≤ η * Threshold.axial ν r :=
    (inv_mul_le_iff₀ he).mp (hd hν r hr)
  refine ⟨fun r hr => (drop _ hr).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (hν.axial_nonneg r)),?_⟩
  intro r S a b g V W hw hp hv
  have ha := hν.amplitude_pos (r/4)
  have hz := (hν.axial_nonneg r).trans hw
  have hf (x : Site) (hx : x ∈ S) := g.right _ hx
  have hpair (z : Site) (hz : z ∈ localSites S a r) : twoPoint ν (b-z) ≤ W := by
    rcases hz with rfl|⟨x,hx,hz'⟩
    · exact hp
    exact (Length.Return.Label.magnetic hν (hz'.boundary (hf x hx))).trans hw
  have hm (x : Site) (hx : x ∈ S) (y : Fin 3) :
      Bridge.fourPoint ν x x b (tip r y x) ≤ V/9 * W := by
    refine (Length.Return.Label.local_upper hν ((hf x hx).mono (by omega))
      (show Far r (tip r y x) x from (tip_dist ..).ge)).trans ?_
    exact mul_le_mul (by linarith only [hv]) hw (hν.axial_nonneg _) (by linarith only [ha,hv])
  have hq := Length.Return.Label.estimate g hν (B := V/9) (by linarith only [ha,hv]) hz hpair hm
    h₁ ((drop _ g.pos).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hν.axial_nonneg r))) (hl hν)
  rw [show 9*(V/9) = V by ring] at hq
  exact hh hν hq le_rfl

theorem full (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧ ∀ {ν}, Active ν →
      (∀ r : ℕ, 0 < r → Threshold.axial ν (D*r) ≤ small m * Threshold.axial ν r) ∧
      Full ν m D C := by
  obtain ⟨D,C,hD,hC,h⟩ := priced m
  refine ⟨D,C,hD,hC,?_⟩
  intro ν hν
  refine ⟨(h hν).1,?_⟩
  intro r S a b g V hba hv
  have hh := (h hν).2 r g le_rfl (Length.Return.Label.magnetic hν hba) hv
  have heq : fee ν r b (Threshold.axial ν r) = fun _ => rate ν r := by
    funext x
    unfold fee
    split
    · rw [← Length.Return.Label.rate_sq hν,sq,
        mul_div_cancel_right₀ _ (Length.Return.Label.rate_pos hν r).ne']
    rfl
  rwa [heq] at hh

open NearLeg.Label (Bound value price_cons price_nil)
open Dipole.Label (atSites doubles)

variable {X Y : List Site} {x t a : Site}

theorem auxiliary (h : Full ν m D C) (hν : Active ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length + Y.length = m) (hb : X.length = Y.length+1)
    (hv : 72 * amplitude ν (r/4) ≤ V) (hx : x ∈ X) (ha : Offset r x a) :
    Dipole.corr ν (source X Y a t) ≤ C * V^m * Threshold.axial ν r := by
  have he := s.location (List.mem_append_left _ hx) (.inr ha)
  have hs := h r he (s.leg (List.mem_append_left _ hx) ha.dist.le) hv
    X Y [] [a,t] hm.le le_rfl (s.exchanged hx ha) (by simp [hb]; omega)
  simp only [Bound,value,atSites,doubles,labels_cons,labels_nil,mul_one,NearLeg.Label.cost,
    hm,price_cons,price_nil] at hs
  rw [← Length.Return.Label.rate_sq hν,sq]
  exact hs.trans_eq (by ring)

theorem center (h : Full ν m D C) (hν : Active ν)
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
  rw [← Length.Return.Label.rate_sq hν,sq]
  refine le_trans (le_of_eq ?_) (hs.trans_eq (by ring))
  rw [source,label_remove hT]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div,ofMul_pow]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
end
