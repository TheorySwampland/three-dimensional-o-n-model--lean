module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Control

/-! Separate a short ordinary leg from a list of remote double labels.
The constants do not depend on the selected temperature or on the
distance from the current lattice scale to the mass threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label

open Thermal.Length
open Return (Active)
open NonGaussian
open MeasureTheory Threshold Relative Relative.Weak NearLeg
open StatisticalMechanics.PhaseDiagram
open Bridge.Arm (labels legSum)
open Charge.Tail (radius radius_sub)
open Critical (slidingConstant slidingConstant_pos)
open Dipole (corr)
open Dipole.Label (Far)
open Encounter
open Qualification (amplitude amplitude_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

/-- The correlations of the free state in the form of a residual state. -/
def lattice (hν : Active ν) : State where
  read := corr ν
  one := Dipole.corr_one ν
  nonneg := hν.corr_nonneg
  inv := Dipole.corr_inv ν
  ginibre := hν.corr_ginibre
  leg := hν.corr_leg

theorem lattice_pair (hν : Active ν) (x y : Site) :
    (lattice hν).pair x y = twoPoint ν (x-y) := hν.corr_dipole x y

theorem lattice_visit (hν : Active ν) (x u v : Site) :
    (lattice hν).visit x u v = Bridge.fourPoint ν x x u v := by
  simp only [State.visit,lattice,sq]
  rfl

theorem lattice_interior (hν : Active ν) (A : Finset Site) :
    Interior ν (lattice hν) A where
  lower x _ y _ := by
    rw [lattice_pair]
    linarith only [hν.twoPoint_nonneg (x-y)]
  pair x _ y _ := (lattice_pair hν x y).le
  visit x _ u _ v _ := (lattice_visit hν x u v).le
  source _ _ _ _ _ _ _ := le_rfl

/-- The box density at a larger radius is at most a fixed multiple. -/
theorem density_far (hν : Active ν) {r R : ℕ} (hr : 0 < r) (h : r ≤ R) :
    boxDensity ν R ≤ slidingConstant * boxDensity ν r := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (hr.trans_le h)
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hs := slidingConstant_pos
  have hb := Record.Axis.regular_positive hν.regular r
  have hrR : (r:ℝ) ≤ R := Nat.cast_le.mpr h
  have hh := Critical.sliding_of_reflection hν.regular.reflection hν.regular.symmetric hν.regular.nonneg hr h
  have hu : boxSum ν R / (R:ℝ)^3 = boxSum ν R / (R:ℝ)^2 / R := by field_simp
  have hv : slidingConstant * (boxSum ν r / (r:ℝ)^3) = slidingConstant * (boxSum ν r / (r:ℝ)^2) / r := by
    field_simp
  rw [boxDensity,boxDensity,hu,hv]
  exact div_le_div₀ (by positivity) hh hr' hrR

private theorem offset_pair (hν : Active ν) {x y : Site} {r : ℕ} (h : Offset r x y) :
    twoPoint ν (x-y) = Threshold.axial ν r := by
  rcases h with rfl|rfl
  · rw [← neg_sub,hν.twoPoint_neg,Return.Label.tip_axial hν]
  · exact Return.Label.tip_axial hν ..

open Relative.Weak

section
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State} {A : Finset Site}
  {X Y : List Site} {w t : Site} {D r m : ℕ} {a V C H : ℝ} {f : Site → Site}

theorem interior_pad (h : Interior ν J A) (hν : Active ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length ≤ m) (hx : ∀ z ∈ X, z ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (hd : axial ν (D*r) ≤ small m * axial ν r) :
    (axial ν r / 4)^X.length ≤ J.read (pad f X) := by
  have hp (z) (hz : z ∈ X) := List.mem_append_left Y hz
  refine pad_lower (hν.axial_pos _) (List.nodup_append.mp s.nodup).1 hm
    (fun z hz => ?_) (fun z hz y hy => ?_) (fun z hz y hy he => ?_)
    (fun z hz y hy he => ?_)
  · rw [← offset_pair hν (ho z hz)]
    exact h.lower z (hx z hz) _ (hf z hz)
  · exact (h.pair z (hx z hz) _ (hf y hy)).trans
      (Return.Label.magnetic hν (s.inward (hp _ hy) (hp _ hz) (ho _ hy)).symm)
  · exact (h.pair z (hx z hz) y (hx y hy)).trans
      (Return.Label.magnetic hν ((s.apart (hp _ hz) (hp _ hy) he).mono (by omega)))
  exact (h.pair _ (hf z hz) _ (hf y hy)).trans
    ((Return.Label.magnetic hν (s.other (hp _ hz) (hp _ hy) (ho z hz).dist.le (ho y hy).dist.le he)).trans hd)

theorem weak_interior (h : Interior ν J A) (hν : Active ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length+Y.length = m) (hb : X.length = Y.length+1)
    (hx : ∀ z ∈ X++Y, z ∈ A) (ht : t ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (hd : axial ν (D*r) ≤ small m * axial ν r)
    (hg : Full ν m D C) (hc : 1 ≤ C) (ha : 0 ≤ a)
    (hv : 72 * amplitude ν (r/4) ≤ V) (hh : 0 ≤ H)
    (hw : ∀ z ∈ X, a * J.pair z w ≤ H)
    (hw' : ∀ x ∈ X, ∀ z ∈ X, a * J.visit x w (f z) ≤ V * H) :
    a * J.read (Weak.source X Y w t) ≤ overhead m * C * V^m * H := by
  have hp (z) (hz : z ∈ X) := List.mem_append_left Y hz
  have hs (z) (hz : z ∈ X) := hx z (hp z hz)
  have hA := hν.amplitude_pos (r/4)
  have hr : Receiver J f X w a (axial ν r) V H := by
    refine ⟨ha,hν.axial_pos _,by linarith,hh,?_,?_,hw,hw'⟩
    · intro z hz y hy
      exact (h.pair z (hs z hz) _ (hf y hy)).trans
        (Return.Label.magnetic hν (s.inward (hp _ hy) (hp _ hz) (ho _ hy)).symm)
    intro x h₁ y h₂ z h₃
    refine (h.visit _ (hs x h₁) _ (hf y h₂) _ (hf z h₃)).trans
      ((Return.Label.local_upper hν (s.inward (hp _ h₂) (hp _ h₁) (ho _ h₂))
        (s.inward (hp _ h₃) (hp _ h₁) (ho _ h₃))).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (hν.axial_nonneg _)
  exact price hr (by linarith) (by omega) (by omega)
    (interior_pad h hν s (by omega) hs hf ho hd)
    (fun z hz => (h.source X Y hx _ (hs z hz) _ ht).trans (Label.center hg hν s hm hb hv hz))
    (fun z hz => (h.source X Y hx _ (hf z hz) _ ht).trans
      (Label.auxiliary hg hν s hm hb hv hz (ho _ hz)))

end

theorem auxiliary_full (hρ : 0 ≤ ρ) (hρ' : ρ < 3) {m D : ℕ}
    {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, 0 < C' ∧ ∀ τ : Band, let ν := XY.freeState τ;
       (∀ r : ℕ, 0 < r → axial ν (D*r) ≤ small m * axial ν r)
    → Full ν m D C →
    ∀ (r i : ℕ) (X Y : List Site) (z t e : Site),
      Spaced (X++Y) t (D*r) r → X.length + Y.length = m → X.length = Y.length + 1 →
      z ∈ X → (2:ℝ)^i ≤ ‖e‖ → ‖e‖ ≤ 2*(2:ℝ)^i → 4*2^i ≤ r →
        corr ν (Weak.source X Y (z+e) t) ≤
          C' * (72 * amplitude ν (r/4))^(m-1) *
            (72 * amplitude ν (r/4) * axial ν (2^i) + width ν ρ i * boxDensity ν r) := by
  obtain ⟨Z,hZ,hc⟩ := Ratio.control hρ hρ'
  have hs := slidingConstant_pos
  let K := Z * slidingConstant
  have hK : 0 < K := mul_pos (zero_lt_one.trans_le hZ) hs
  have ho : 0 ≤ overhead m := by unfold overhead; positivity
  refine ⟨(overhead m + 1) * C * (1+K),by positivity,?_⟩
  intro τ ν hd hg r i X Y z t e s hm hb hz he he' hr
  have hν : Active ν := Return.Active.band τ
  have hr₀ := s.pos
  have hri : 2^i ≤ r := le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hr
  have hr' : 4*(2:ℝ)^i ≤ r := by exact_mod_cast hr
  have hp (y) (hy : y ∈ X) := List.mem_append_left Y hy
  have hA := hν.amplitude_pos (r/4)
  have hw := Ratio.Window.width_pos hν ρ i
  have hb₀ := Ratio.Window.density_pos hν hr₀
  have hax := hν.axial_pos (2^i)
  set V := 72 * amplitude ν (r/4) with hV
  have hV₀ : 0 < V := by positivity
  let H := axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) / V
  have hH : V * H = V * axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) := by
    unfold H
    field_simp
  have hnear : dist (z+e) z = ‖e‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hpow : 0 < (2:ℝ)^i := by positivity
  -- the short leg is far from every other mark
  have hfar {y : Site} (hy : y ∈ X) (hne : y ≠ z) : Far r (z+e) y := by
    have h₁ := s.apart (hp _ hy) (hp _ hz) hne
    have h₂ := dist_triangle y (z+e) z
    have h₃ : (r:ℝ) ≤ D*r := by exact_mod_cast s.le
    unfold Far at *
    push_cast at h₁
    rw [dist_comm (z+e) y]
    linarith only [h₁,h₂,h₃,hnear,he',hr',hpow]
  let f := Mirror.tip r 0
  have hf (y : Site) : Offset r y (f y) := .inl rfl
  let A := (X++Y++[t]++X.map f).toFinset
  have hmem {y : Site} (hy : y ∈ X++Y++[t]++X.map f) : y ∈ A := List.mem_toFinset.mpr hy
  have key := weak_interior (lattice_interior hν A) (w := z+e) (a := 1) (V := V) (H := H) (f := f) hν s hm hb
    (fun y hy => hmem (List.mem_append_left _ (List.mem_append_left _ hy)))
    (hmem (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self t))))
    (fun y hy => hmem (List.mem_append_right _ (List.mem_map_of_mem hy))) (fun y _ => hf y)
    (hd r hr₀) hg hC zero_le_one le_rfl (by positivity) ?_ ?_
  · rw [one_mul] at key
    refine key.trans ?_
    have hm₀ : 0 < m := by omega
    have hv : V^m = V^(m-1)*V := by rw [← pow_succ,Nat.sub_add_cancel hm₀]
    rw [hv,show overhead m * C * (V^(m-1)*V) * H = overhead m * C * V^(m-1) * (V*H) by ring,hH]
    have h₁ : V * axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) ≤
        (1+K) * (V * axial ν (2^i) + width ν ρ i * boxDensity ν r) := by
      linarith only [mul_nonneg hK.le (mul_pos hV₀ hax).le,mul_pos hw hb₀]
    calc _ ≤ (overhead m + 1) * C * V^(m-1) *
          ((1+K) * (V * axial ν (2^i) + width ν ρ i * boxDensity ν r)) := by gcongr; linarith only
      _ = _ := by ring
  · intro y hy
    rw [one_mul,lattice_pair]
    refine (Return.Label.magnetic hν (r := 2^i) ?_).trans (le_add_of_nonneg_right (by positivity))
    by_cases hne : y = z
    · rw [hne,Far,dist_comm,hnear]
      exact_mod_cast he
    · exact (hfar hy hne).symm.mono hri
  · intro x hx y hy
    rw [one_mul,lattice_visit,hH]
    have hyx := s.inward (hp _ hy) (hp _ hx) (hf y)
    by_cases hne : x = z
    · subst x
      rw [Return.Label.center hν,add_sub_cancel_left]
      have hl : (r:ℝ) ≤ ‖f y - z‖ := by rw [← dist_eq_norm]; exact hyx
      have h₁ := hc τ τ.property i e (f y - z) he (by linarith only [hl,hr',hpow])
      have h₂ : boxDensity ν (radius (f y - z)) ≤ slidingConstant * boxDensity ν r :=
        density_far hν hr₀ (by exact_mod_cast (cast_radius (f y - z)).symm ▸ hl)
      refine h₁.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      calc _ ≤ Z * (slidingConstant * boxDensity ν r) * width ν ρ i := by gcongr
        _ = _ := by unfold K; ring
    · refine (Return.Label.local_upper hν (hfar hx hne) hyx).trans (le_trans ?_
        (le_add_of_nonneg_right (by positivity)))
      exact mul_le_mul (by linarith only [hA,hV]) (hν.regular.axial_antitone hri)
        (hν.axial_nonneg _) hV₀.le


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
end
