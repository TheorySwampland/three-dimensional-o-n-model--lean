module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label

/-! Two ordinary endpoints can coincide. In that case leave the remote
slot empty and put both negative labels on the local endpoint. -/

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


open NearLeg.Label (Bound value price_cons price_nil)
open Dipole.Label (atSites doubles)

def Double (ν : ProbabilityMeasure (SpinConfiguration 2)) (m D : ℕ) (C : ℝ) : Prop :=
  ∀ {X Y : List Site} {a b : Site} {r : ℕ},
    Spaced (X++Y) a (D*r) r → (∀ x ∈ X++Y, Far (2*r) b x) →
    X.length + Y.length = m → X.length = Y.length + 1 →
    Dipole.corr ν (source X Y a b) ≤ C * (72*amplitude ν (r/4))^m *
      (Threshold.axial ν r + twoPoint ν (b-a))

private theorem remote (P : List Site) (a : Site) (r : ℕ) :
    ∃ t : Site, Far r t a ∧ ∀ z ∈ P, Far (2*r) t z := by
  obtain ⟨R,hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ P, dist a z ≤ R := by
    induction P with
    | nil => exact ⟨0,le_rfl,by simp⟩
    | cons x P ih =>
      obtain ⟨R,hR,hh⟩ := ih
      refine ⟨max R (dist a x),hR.trans (le_max_left ..),?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|he
      · exact le_max_right ..
      exact (hh z he).trans (le_max_left ..)
  obtain ⟨n,hn⟩ := exists_nat_gt (R+2*r)
  refine ⟨tip n 0 a,?_,?_⟩
  · unfold Far
    rw [tip_dist]
    linarith only [hn,hR.1,Nat.cast_nonneg (α := ℝ) r]
  intro z hz
  have ht := dist_triangle (tip n 0 a) z a
  rw [tip_dist,dist_comm z a] at ht
  unfold Far
  push_cast
  linarith only [ht,hR.2 _ hz,hn]

variable {X Y : List Site} {a b t : Site}

private theorem local_pair (s : Spaced (X++Y) a (D*r) r)
    (hb : ∀ x ∈ X++Y, Far (2*r) b x) (ht : ∀ x ∈ X++Y, Far (2*r) t x)
    (hne : a ≠ t) (he : b = t ∨ b = a) :
    ∃ g : Location {z | z ∈ X++Y} a t (D*r) r, Layout g.domain X Y [] [a,b] := by
  have ha (x) (hx : x ∈ X++Y) : Far r a x := (s.last _ hx).mono (by omega)
  have hb' (x) (hx : x ∈ X++Y) : Far r b x := (hb _ hx).mono (by omega)
  let g : Location {z | z ∈ X++Y} a t (D*r) r :=
    ⟨s.pos,s.le,hne,fun _ hx _ hy hxy => s.apart hx hy hxy,
      fun _ hx _ hz _ => s.leg hx hz.dist_le,ht⟩
  refine ⟨g,s.nodup,⟨fun _ hx => List.mem_append_left _ hx,by simp,?_⟩,
    ⟨fun _ hx => List.mem_append_right _ hx,?_,by simp⟩,by simp,?_,by simp⟩
  · intro x hx hz
    have hm := List.mem_append_left Y hx
    rcases List.mem_cons.mp hz with h|h
    · exact far_ne s.pos (ha _ hm) h.symm
    exact far_ne s.pos (hb' _ hm) (List.mem_singleton.mp h).symm
  · intro x hx z hz hu
    have hm := List.mem_append_right X hx
    have hu' : zone r x z := hu
    have hf : Far r z z := by
      rcases List.mem_cons.mp hz with rfl|h
      · exact hu'.boundary (s.last x hm)
      obtain rfl := List.mem_singleton.mp h
      exact hu'.boundary (hb x hm)
    exact far_ne s.pos hf rfl
  intro z hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact .inr (.inl rfl)
  obtain rfl := List.mem_singleton.mp h
  exact he.elim (fun e => .inl e) (fun e => .inr (.inl e))

theorem together (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 1 ≤ C ∧ ∀ {ν}, Active ν →
      (∀ r : ℕ, 0 < r → Threshold.axial ν (D*r) ≤ small m * Threshold.axial ν r) ∧
      Full ν m D C ∧ Double ν m D C := by
  obtain ⟨D,C,hD,hC,h⟩ := priced m
  refine ⟨D,C,hD,hC,?_⟩
  intro ν hν
  obtain ⟨hd,hq⟩ := h hν
  refine ⟨hd,?_,?_⟩
  · intro r S a b g V hba hv
    have hh := hq r g le_rfl (Length.Return.Label.magnetic hν hba) hv
    have heq : fee ν r b (Threshold.axial ν r) = fun _ => rate ν r := by
      funext x
      unfold fee
      split
      · rw [← Length.Return.Label.rate_sq hν,sq,
          mul_div_cancel_right₀ _ (Length.Return.Label.rate_pos hν r).ne']
      rfl
    rwa [heq] at hh
  intro X Y a b r s hb hm hl
  let W := Threshold.axial ν r + twoPoint ν (b-a)
  let V := 72 * amplitude ν (r/4)
  have hw : Threshold.axial ν r ≤ W := le_add_of_nonneg_right (hν.twoPoint_nonneg _)
  obtain ⟨t,ht,he,hh⟩ : ∃ t : Site, (∀ z ∈ X++Y, Far (2*r) t z) ∧
      (b = t ∨ b = a) ∧ a ≠ t ∧ twoPoint ν (t-a) ≤ W := by
    by_cases hba : b = a
    · obtain ⟨t,hf,ht⟩ := remote (X++Y) a r
      exact ⟨t,ht,.inr hba,(far_ne s.pos hf).symm,
        (Length.Return.Label.magnetic hν hf).trans hw⟩
    exact ⟨b,hb,.inl rfl,Ne.symm hba,le_add_of_nonneg_left (hν.axial_nonneg _)⟩
  obtain ⟨g,hg⟩ := local_pair s hb ht hh.1 he
  have hs := hq r g hw hh.2 (show 72 * amplitude ν (r/4) ≤ V from le_rfl)
    X Y [] [a,b] hm.le le_rfl hg (by simp; omega)
  simp only [Bound,value,atSites,doubles,labels_cons,labels_nil,mul_one,NearLeg.Label.cost,
    hm,price_cons,price_nil] at hs
  have hp : fee ν r t W a * fee ν r t W b ≤ W := by
    rw [fee,ite_eq_right hh.1,fee]
    split
    · rw [mul_div_cancel₀ _ (Length.Return.Label.rate_pos hν r).ne']
    rw [← sq,Length.Return.Label.rate_sq hν]
    exact hw
  have hz : 0 ≤ C * V^m := by
    have hc := zero_le_one.trans hC
    have hv : 0 < V := mul_pos (by norm_num) (hν.amplitude_pos _)
    positivity
  refine hs.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
end
