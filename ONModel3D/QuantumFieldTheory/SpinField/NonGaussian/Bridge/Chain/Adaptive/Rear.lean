module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Receive

/-! Separated words with one end at the marks and the other end far away. The far end is exchanged
in the undamaged state, with shifted centres as pads. The remaining words have both ends at the
marks, so the far end enters only through the bound H of its legs and marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge.Arm Relative Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open Charge.Tail (radius radius_sub)
open Critical (slidingConstant slidingConstant_pos)
open Dipole (corr)
open Dipole.Label (Far)
open Encounter
open NearLeg (width width_pos control)
open NearLeg.Mirror (tip tip_dist magnetic local_upper)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos boxDensity boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : List Site} {w t z z' : Site} {m D r : ℕ}
  {C ρ : ℝ}

theorem source_comm (X Y : List Site) (w t : Site) : Weak.source X Y w t = Weak.source X Y t w := by
  simp only [Weak.source,mul_comm]

/-- The exchange of a weak leg with the shifted centres as pads. -/
theorem interior_exchange (hν : IsFreeBoundaryState betaChi ν) {J : State} {A : Finset Site}
    (h : Interior ν J A) (s : Spaced (X++Y) z' (D*r) r) (hm : X.length + Y.length = m)
    (hd : axial ν (D*r) ≤ small m * axial ν r) (hx : ∀ x ∈ X++Y, x ∈ A) (hf : ∀ x ∈ X, tip r 0 x ∈ A)
    {a H B₁ B₂ : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ x ∈ X, a * J.pair x w ≤ H)
    (hv : ∀ x ∈ X, ∀ y ∈ X, a * J.visit x w (tip r 0 y) ≤ 72 * amplitude ν (r/4) * H)
    (h₁ : ∀ x ∈ X, J.read (Weak.source X Y x t) ≤ B₁)
    (h₂ : ∀ x ∈ X, J.read (Weak.source X Y (tip r 0 x) t) ≤ B₂) :
    a * J.read (Weak.source X Y w t) * axial ν r ≤
      overhead m * (B₁ * (72 * amplitude ν (r/4)) + B₂) * H := by
  have hp (x) (hx : x ∈ X) := List.mem_append_left Y hx
  have ho (y : Site) : Offset r y (tip r 0 y) := .inl rfl
  have hA := amplitude_pos hν (r/4)
  have hr : Receiver J (tip r 0) X w a (axial ν r) (72 * amplitude ν (r/4)) H := by
    refine ⟨ha,axial_pos hν _,by positivity,hH,?_,?_,hw,hv⟩
    · intro x hx' y hy
      exact (h.pair x (hx x (hp x hx')) _ (hf y hy)).trans
        (magnetic hν (s.inward (hp _ hy) (hp _ hx') (ho _)).symm)
    · intro x k₁ y k₂ u k₃
      refine (h.visit _ (hx x (hp x k₁)) _ (hf y k₂) _ (hf u k₃)).trans
        ((local_upper hν (s.inward (hp _ k₂) (hp _ k₁) (ho _))
          (s.inward (hp _ k₃) (hp _ k₁) (ho _))).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (axial_pos hν _).le
  have key := split_price_ratio hr (c := 1) (Y := Y) (t := t) one_pos le_rfl hB₁ hB₂
    (by omega : X.length ≤ m) (by
      rw [one_mul]
      exact h.support hν s (by omega) (fun x hx' => hx x (hp x hx')) hf (fun x _ => ho x) hd) h₁ h₂
  rwa [one_pow,one_mul] at key

/-- A short leg next to a mark, with the other end at a mark or at a shifted mark. -/
theorem twin (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (h2 : 2 ≤ m)
    (hC : 1 ≤ C) (hd : ∀ r : ℕ, 0 < r → axial ν (D*r) ≤ small m * axial ν r) (hg : Full ν m D C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (r i : ℕ) (X Y : List Site) (a₀ z e : Site),
      Spaced (X++Y) a₀ (D*r) r → X.length + Y.length = m → X.length = Y.length+1 → z ∈ X →
      ‖e‖ = (2:ℝ)^i → 4*2^i ≤ r → ∀ x ∈ X,
      corr ν (Weak.source X Y (z+e) x) * axial ν r ≤
        C' * (72 * amplitude ν (r/4) / axial ν r + 1) * axial ν r * (72 * amplitude ν (r/4))^(m-2) *
          (72 * amplitude ν (r/4) * axial ν (2^i) + width ν ρ i * boxDensity ν r) ∧
      corr ν (Weak.source X Y (z+e) (tip r 0 x)) ≤ C' * (72 * amplitude ν (r/4))^(m-1) *
          (72 * amplitude ν (r/4) * axial ν (2^i) + width ν ρ i * boxDensity ν r) := by
  obtain ⟨Z,hZ,hc⟩ := control hν hρ hρ'
  have hs := slidingConstant_pos
  let K := Z * slidingConstant
  have hK : 0 < K := mul_pos (zero_lt_one.trans_le hZ) hs
  have ho : 0 ≤ overhead m := by unfold overhead; positivity
  refine ⟨(overhead m + 1) * (2*C) * (1+K),by positivity,?_⟩
  intro r i X Y a₀ z e s hm hb hz he hr x hx
  have hr₀ := s.pos
  have hri : 2^i ≤ r := le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hr
  have hr' : 4*(2:ℝ)^i ≤ r := by exact_mod_cast hr
  have hp (y) (hy : y ∈ X) := List.mem_append_left Y hy
  have hA := amplitude_pos hν (r/4)
  have hw := width_pos hν ρ i
  have hb₀ := boxDensity_pos hν hr₀
  have hax := axial_pos hν (2^i)
  have hgr := axial_pos hν r
  set V := 72 * amplitude ν (r/4) with hV
  have hV₀ : 0 < V := by positivity
  let H := axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) / V
  have hH : V * H = V * axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) := by
    unfold H
    field_simp
  have hH₀ : 0 ≤ H := by positivity
  have hnear : dist (z+e) z = ‖e‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hpow : 0 < (2:ℝ)^i := by positivity
  have hfar {y : Site} (hy : y ∈ X) (hne : y ≠ z) : Far r (z+e) y := by
    have h₁ := s.apart (hp _ hy) (hp _ hz) hne
    have h₂ := dist_triangle y (z+e) z
    have h₃ : (r:ℝ) ≤ D*r := by exact_mod_cast s.le
    unfold Far at *
    push_cast at h₁
    rw [dist_comm (z+e) y]
    linarith only [h₁,h₂,h₃,hnear,he,hr',hpow]
  have hf (y : Site) : Offset r y (tip r 0 y) := .inl rfl
  let A := (X++Y++X.map (tip r 0)).toFinset
  have hmem {y : Site} (hy : y ∈ X++Y++X.map (tip r 0)) : y ∈ A := List.mem_toFinset.mpr hy
  have hleg : ∀ y ∈ X, 1 * (lattice hν).pair y (z+e) ≤ H := by
    intro y hy
    rw [one_mul,lattice_pair]
    refine (magnetic hν (r := 2^i) ?_).trans (le_add_of_nonneg_right (by positivity))
    by_cases hne : y = z
    · rw [hne,Far,dist_comm,hnear,he]
      push_cast
      exact le_rfl
    · exact (hfar hy hne).symm.mono hri
  have hvis : ∀ x ∈ X, ∀ y ∈ X, 1 * (lattice hν).visit x (z+e) (tip r 0 y) ≤ V * H := by
    intro x hx y hy
    rw [one_mul,lattice_visit,hH]
    have hyx := s.inward (hp _ hy) (hp _ hx) (hf y)
    by_cases hne : x = z
    · subst x
      rw [NearLeg.Mirror.center hν,add_sub_cancel_left]
      have hl : (r:ℝ) ≤ ‖tip r 0 y - z‖ := by rw [← dist_eq_norm]; exact hyx
      have h₁ := hc i e (tip r 0 y - z) he.ge (by linarith only [hl,hr',hpow])
      have h₂ : boxDensity ν (radius (tip r 0 y - z)) ≤ slidingConstant * boxDensity ν r := by
        refine density_far hν hr₀ ?_
        have : (r:ℝ) ≤ (radius (tip r 0 y - z):ℝ) := by rw [radius_sub]; exact hyx
        exact_mod_cast this
      refine h₁.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      calc _ ≤ Z * (slidingConstant * boxDensity ν r) * width ν ρ i := by gcongr
        _ = _ := by unfold K; ring
    · refine (local_upper hν (hfar hx hne) hyx).trans (le_trans ?_
        (le_add_of_nonneg_right (by positivity)))
      exact mul_le_mul (by linarith only [hA,hV]) (Threshold.axial_antitone hν hri) hgr.le hV₀.le
  have hAX (y : Site) (hy : y ∈ X++Y) : y ∈ A := hmem (List.mem_append_left _ hy)
  have hAt (y : Site) (hy : y ∈ X) : tip r 0 y ∈ A := hmem (List.mem_append_right _ (List.mem_map_of_mem hy))
  have pm : V^(m-1) = V^(m-2)*V := by rw [← pow_succ]; congr 1; omega
  have pm' : V^m = V^(m-2)*V*V := by rw [mul_assoc,← sq,← pow_add]; congr 1; omega
  set G := axial ν r
  set P := V * axial ν (2^i) + width ν ρ i * boxDensity ν r
  have hP : 0 ≤ P := by positivity
  have hHP : V * H ≤ (1+K) * P := by
    rw [hH]
    linarith only [mul_nonneg hK.le (mul_pos hV₀ hax).le,mul_pos hw hb₀]
  have key₁ := interior_exchange (w := z+e) (t := x) (a := 1) (H := H)
    (B₁ := C * (V^(m-1) + V^(m-2)*G)) (B₂ := C * V^(m-1) * G) hν (lattice_interior hν A) s hm (hd r hr₀)
    hAX hAt zero_le_one hH₀ (by positivity) (by positivity) hleg hvis
    (fun y hy => centre_centre hν hg s hm hb hC hx hy) (fun y hy => shift_centre hν hg s hm hb hx hy)
  have key₂ := interior_exchange (w := z+e) (t := tip r 0 x) (a := 1) (H := H)
    (B₁ := C * V^(m-1) * G) (B₂ := C * V^m * G) hν (lattice_interior hν A) s hm (hd r hr₀)
    hAX hAt zero_le_one hH₀ (by positivity) (by positivity) hleg hvis
    (fun y hy => by
      change corr ν _ ≤ _
      rw [source_comm]; exact shift_centre hν hg s hm hb hy hx)
    (fun y hy => shift_shift hν hg s hm hb hx hy)
  rw [one_mul] at key₁ key₂
  constructor
  · refine key₁.trans ?_
    have e₁ : (C * (V^(m-1) + V^(m-2)*G) * V + C * V^(m-1) * G) * H =
        C * (V/G + 2) * G * V^(m-2) * (V*H) := by
      rw [pm]
      field_simp
      ring
    have hq : 0 ≤ V/G := by positivity
    calc _ = overhead m * (C * (V/G + 2) * G * V^(m-2) * (V*H)) := by rw [mul_assoc (overhead m),e₁]
      _ ≤ (overhead m + 1) * (C * (2*(V/G + 1)) * G * V^(m-2) * ((1+K)*P)) := by
        gcongr <;> linarith
      _ = _ := by ring
  · have e₂ : overhead m * (C * V^(m-1) * G * V + C * V^m * G) * H =
        overhead m * (2*C) * V^(m-1) * (V*H) * G := by
      rw [pm',pm]
      ring
    rw [e₂] at key₂
    refine (le_of_mul_le_mul_right key₂ hgr).trans ?_
    calc _ ≤ (overhead m + 1) * (2*C) * V^(m-1) * ((1+K)*P) := by gcongr; linarith
      _ = _ := by ring

/-- The two readings of the far end which enter the exchange of the near end. -/
theorem rear (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (h2 : 2 ≤ m)
    (hC : 1 ≤ C) (hd : ∀ r : ℕ, 0 < r → axial ν (D*r) ≤ small m * axial ν r) (hg : Full ν m D C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (r i : ℕ) (X Y : List Site) (a₀ : Site) (J : State) (A : Finset Site),
      Interior ν J A → Spaced (X++Y) a₀ (D*r) r → X.length + Y.length = m → X.length = Y.length+1 →
      (∀ x ∈ X++Y, x ∈ A) → (∀ x ∈ X, tip r 0 x ∈ A) → 4*2^i ≤ r → ∀ a H : ℝ, 0 ≤ a → 0 ≤ H →
      (∀ x ∈ X, a * J.pair x a₀ ≤ H) →
      (∀ x ∈ X, ∀ y ∈ X, a * J.visit x a₀ (tip r 0 y) ≤ 72 * amplitude ν (r/4) * H) →
      (∀ z ∈ X, a * J.read (Weak.source X Y z a₀) ≤
        C' * (72 * amplitude ν (r/4) / axial ν r + 1) * (H / axial ν r) *
          ((72 * amplitude ν (r/4))^(m-1) * axial ν r)) ∧
      ∀ z ∈ X, ∀ e : Site, ‖e‖ = (2:ℝ)^i → z+e ∈ A → a * J.read (Weak.source X Y (z+e) a₀) ≤
        C' * (72 * amplitude ν (r/4) / axial ν r + 1) * (H / axial ν r) *
          ((72 * amplitude ν (r/4))^(m-1) *
            (72 * amplitude ν (r/4) * axial ν (2^i) + width ν ρ i * boxDensity ν r)) := by
  obtain ⟨C₁,hC₁,htw⟩ := twin hν hρ hρ' h2 hC hd hg
  have ho : 0 ≤ overhead m := by unfold overhead; positivity
  refine ⟨(overhead m + 1) * (2*C + 2*C₁),by positivity,?_⟩
  intro r i X Y a₀ J A hJ s hm hb hXA htA hi a H ha hH hw hv
  have hr₀ := s.pos
  have hA := amplitude_pos hν (r/4)
  have hwi := width_pos hν ρ i
  have hb₀ := boxDensity_pos hν hr₀
  have hax := axial_pos hν (2^i)
  have hgr := axial_pos hν r
  have hp (y) (hy : y ∈ X) := List.mem_append_left Y hy
  set V := 72 * amplitude ν (r/4) with hV
  have hV₀ : 0 < V := by positivity
  set G := axial ν r
  set P := V * axial ν (2^i) + width ν ρ i * boxDensity ν r
  have hP : 0 ≤ P := by positivity
  have hq : 0 ≤ V/G := by positivity
  have pm : V^(m-1) = V^(m-2)*V := by rw [← pow_succ]; congr 1; omega
  constructor
  · intro z hz
    have key := interior_exchange (w := a₀) (t := z) (a := a) (H := H)
      (B₁ := C * (V^(m-1) + V^(m-2)*G)) (B₂ := C * V^(m-1) * G) hν hJ s hm (hd r hr₀) hXA htA ha hH
      (by positivity) (by positivity) hw hv
      (fun y hy => (hJ.source X Y hXA _ (hXA y (hp y hy)) _ (hXA z (hp z hz))).trans
        (centre_centre hν hg s hm hb hC hz hy))
      (fun y hy => (hJ.source X Y hXA _ (htA y hy) _ (hXA z (hp z hz))).trans
        (shift_centre hν hg s hm hb hz hy))
    rw [source_comm] at key
    refine ((le_div_iff₀ hgr).mpr key).trans ?_
    have e₁ : overhead m * (C * (V^(m-1) + V^(m-2)*G) * V + C * V^(m-1) * G) * H / G =
        overhead m * C * (V/G + 2) * (H/G) * (V^(m-1) * G) := by
      rw [pm]
      field_simp
      ring
    rw [e₁]
    calc _ ≤ (overhead m + 1) * (C * (2*(V/G + 1))) * (H/G) * (V^(m-1) * G) := by
          rw [mul_assoc (overhead m)]
          gcongr <;> linarith
      _ ≤ (overhead m + 1) * ((2*C + 2*C₁) * (V/G + 1)) * (H/G) * (V^(m-1) * G) := by
          have : C * (2*(V/G + 1)) ≤ (2*C + 2*C₁) * (V/G + 1) := by
            nlinarith [mul_nonneg hC₁.le (by linarith : 0 ≤ V/G + 1)]
          gcongr
      _ = _ := by ring
  · intro z hz e he hzA
    have key := interior_exchange (w := a₀) (t := z+e) (a := a) (H := H)
      (B₁ := C₁ * (V/G + 1) * V^(m-2) * P) (B₂ := C₁ * V^(m-1) * P) hν hJ s hm (hd r hr₀) hXA htA ha hH
      (by positivity) (by positivity) hw hv
      (fun y hy => (hJ.source X Y hXA _ (hXA y (hp y hy)) _ hzA).trans (by
        rw [source_comm]
        have h₁ := (htw r i X Y a₀ z e s hm hb hz he hi y hy).1
        rw [show C₁ * (V/G + 1) * G * V^(m-2) * P = C₁ * (V/G + 1) * V^(m-2) * P * G by ring] at h₁
        exact le_of_mul_le_mul_right h₁ hgr))
      (fun y hy => (hJ.source X Y hXA _ (htA y hy) _ hzA).trans (by
        rw [source_comm]
        exact (htw r i X Y a₀ z e s hm hb hz he hi y hy).2))
    rw [source_comm] at key
    refine ((le_div_iff₀ hgr).mpr key).trans ?_
    have e₁ : overhead m * (C₁ * (V/G + 1) * V^(m-2) * P * V + C₁ * V^(m-1) * P) * H / G =
        overhead m * C₁ * (V/G + 2) * (H/G) * (V^(m-1) * P) := by
      rw [pm]
      field_simp
      ring
    rw [e₁]
    calc _ ≤ (overhead m + 1) * (C₁ * (2*(V/G + 1))) * (H/G) * (V^(m-1) * P) := by
          rw [mul_assoc (overhead m)]
          gcongr <;> linarith
      _ ≤ (overhead m + 1) * ((2*C + 2*C₁) * (V/G + 1)) * (H/G) * (V^(m-1) * P) := by
          have : C₁ * (2*(V/G + 1)) ≤ (2*C + 2*C₁) * (V/G + 1) := by
            nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ C) (by linarith : 0 ≤ V/G + 1)]
          gcongr
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
