module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.After
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Shed

/-! Sound sites and their complement on a general arrival graph.
The two tests for soundness use the axial neighbours and a ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain Bridge.Chain.Marks
open Adaptive (good bad good_seen bad_compl bad_mono around)
open Height.Wave (Space)
open Long.Cone.State (Window place)
open Long.Cone.Order (Seen Medium Windows final final_order final_add final_mono leg
  mass_final mass tally measurable_tally)
open Long.Cone.Calm (ringFloor size_union ratio_rpow size_mono size_measurable)
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}
    {S : Arrival} {v j : ℕ}

def sound (S : Arrival) (j : ℕ) (r : S.I → ℝ) : Set S.I :=
  good S.graph (axisWindow S j) S.q r ∩ good S.graph (ring S j) S.q r

theorem sound_seen (S : Arrival) (j : ℕ) : Seen (sound S j) := fun y =>
  (good_seen S.graph _ S.q y).inter (good_seen S.graph _ S.q y)

theorem sound_compl {r : S.I → ℝ} {y : S.I} (hy : ‖place v S.o (S.loc y)‖ ≤ ρ) (h : y ∉ sound S j r) :
    y ∈ coarse S v (axisWindow S j) ρ r ∪ coarse S v (ring S j) ρ r := by
  by_contra hn
  simp only [Set.mem_union,not_or] at hn
  refine h ⟨?_,?_⟩
  · by_contra hc
    exact hn.1 ⟨hy,by rw [← bad_compl]; exact hc⟩
  · by_contra hc
    exact hn.2 ⟨hy,by rw [← bad_compl]; exact hc⟩

open scoped Classical in
/-- A set of sound sites of the ball has good pads and good rings. -/
theorem sound_pads (hν : IsFreeBoundaryState betaChi ν) (h : Fit ν p A M S v) (hM : 16 ≤ M) (hρ : ρ < 16)
    (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {P : Set S.I} {r : S.I → ℝ}
    (hP : ∀ x ∈ P, x ∈ ball S v ρ ∧ x ∈ sound S j r) :
    GoodPads ν S v r (Finset.univ.filter (· ∈ P)) (axisPad ν S r j) j ∧
      (∀ x ∈ P, ringFloor ν j ≤ around S.graph (ring S j) r x) ∧ ∀ x ∈ P, x ∈ ball S v ρ := by
  refine ⟨goodPads_of_good hν h.indexed h.bounds (frame_domain hM h.ready) fun x hx => ?_,fun x hx => ?_,fun x hx => (hP x hx).1⟩
  · obtain ⟨hb,hs⟩ := hP x (Finset.mem_filter.mp hx).2
    exact ⟨ball_panel hρ S v hb,(axis_frame hin hb).1,(axis_frame hin hb).2,hs.1⟩
  · obtain ⟨hb,hs⟩ := hP x hx
    have h₁ := ring_mass hν h.indexed h.bounds (ball_panel hρ S v hb) (ring_panel hin hb)
      ((ball_region hin hb).trans (frame_domain hM h.ready))
    have h₂ : around S.graph (ring S j) S.q x ≤ 2 * around S.graph (ring S j) r x := hs.2
    unfold ringFloor
    linarith

/-- The sites of the ball which are not sound at the scale 2^j. -/
def shed (S : Arrival) (v j : ℕ) (ρ : ℝ) (r : S.I → ℝ) : Set S.I :=
  {y | y ∈ ball S v ρ ∧ y ∉ sound S j r}

theorem shed_seen (S : Arrival) (v j : ℕ) (ρ : ℝ) : Seen (shed S v j ρ) := fun y =>
  (MeasurableSet.const _).inter (sound_seen S j y).compl

/-- The mean relative volume of the sites which are not sound, after the complete path with clocks. -/
theorem shed_final (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ l, Windows l ρ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v i u : ℕ) (h : Fit ν p A M S v), 2*l.length ≤ v →
        i + u = v → 4 ≤ u →
          2*(2:ℝ)^i < (16-ρ)*2^v → ∀ σ : S.I → ℝ≥0∞, final S.graph σ
            (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞)) (onPanel S v)
              (fun r => (medium hν v S h.ready.nonneg).size (shed S v i ρ r)) S.q ≤
            ENNReal.ofReal (K * ((2:ℝ)^u)^(-γ)) * inflow S v σ := by
  have hE : 0 < A+1 := by linarith
  obtain ⟨c₁,C₁,hc₁,hC₁,h₁⟩ := ring_mean hν hM hE
  obtain ⟨c₂,C,hc₂,hC,h₂⟩ := axis_mean hν hM hE
  refine ⟨min 1 (min (c₁/2) (c₂/2)),lt_min one_pos (lt_min (by positivity) (by positivity)),min_le_left _ _,
    fun l hl => ?_⟩
  set γ := min 1 (min (c₁/2) (c₂/2))
  obtain ⟨B,hB,hb⟩ := coarse_tally (C := A) hν hp hp' hM hρ hA hl
  refine ⟨(B+32^3*C₁) + (B+32^3*C),by positivity,fun S v i u h hlv hiu hu hin σ => ?_⟩
  have hq := h.ready.nonneg
  have hr := h.record
  let N := medium hν v S hq
  have hw : NearLeg.width ν p v ≤ A * Qualification.amplitude ν (2^v) :=
    (hr.width v 0 rfl).trans_eq (by rw [pow_zero,Real.one_rpow,mul_one])
  have h12 : 12*2^i ≤ 2^v := by
    calc 12*2^i ≤ 2^4*2^i := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(4+i) := (pow_add ..).symm
      _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hU : (1:ℝ) ≤ 2^u := one_le_pow₀ one_le_two
  have hε : 0 < ((2:ℝ)^i/2^v)^c₂ := by positivity
  have hε₁ : 0 < ((2:ℝ)^i/2^v)^c₁ := by positivity
  have hbox : boxSum ν (2^v) ≤ (A+1) * (((2:ℝ)^v)^3 * Threshold.axial ν (2^v)) := by
    have h₀ := hr.density v 0 rfl
    have hg := (Threshold.axial_pos hν (2^v)).le
    unfold Threshold.boxDensity at h₀
    push_cast at h₀
    rw [pow_zero,one_pow,mul_one,div_le_iff₀ (by positivity)] at h₀
    refine h₀.trans ?_
    have : 0 ≤ ((2:ℝ)^v)^3 * Threshold.axial ν (2^v) := by positivity
    linarith
  have g₁ := hb S v h.ready (h.power hν hp hp') hlv hw (ring S i) hC₁.le hε₁ (coarse_mean hν hM hρ h.ready fun a =>
    h₁ h.indexed h.ready h.bounds hbox h12 (ball_panel hρ S v)
      (fun x hx => ball_region hin hx) a) σ
  have g₂ := hb S v h.ready (h.power hν hp hp') hlv hw (axisWindow S i) hC.le hε (coarse_mean hν hM hρ h.ready fun a =>
    h₂ h.indexed h.ready h.bounds hbox (by omega)
      (ball_panel hρ S v) (fun x hx => axis_frame hin hx) a) σ
  rw [inflow_scale S v σ (by positivity),ratio_rpow hiu,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)] at g₁
  rw [inflow_scale S v σ (by positivity),ratio_rpow hiu,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)] at g₂
  have e₁ : ((2:ℝ)^u)^(-c₁*(1/2)) ≤ ((2:ℝ)^u)^(-γ) := Real.rpow_le_rpow_of_exponent_le hU (by
    have : γ ≤ c₁/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith)
  have e₂ : ((2:ℝ)^u)^(-c₂*(1/2)) ≤ ((2:ℝ)^u)^(-γ) := Real.rpow_le_rpow_of_exponent_le hU (by
    have : γ ≤ c₂/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith)
  set L : List (S.I → ℝ≥0∞) := l.map N.mark
  have ht := measurable_tally L S.q
  have hc₁ := size_measurable N (coarse_seen S v (ring S i) ρ)
  have hc₂ := size_measurable N (coarse_seen S v (axisWindow S i) ρ)
  calc _ ≤ final S.graph σ [] (onPanel S v) (fun r => tally L S.q r * N.size (shed S v i ρ r)) S.q :=
        final_order S.graph hq _ (size_measurable N (shed_seen S v i ρ))
    _ ≤ final S.graph σ [] (onPanel S v) (fun r =>
        tally L S.q r * N.size (coarse S v (ring S i) ρ r) +
          tally L S.q r * N.size (coarse S v (axisWindow S i) ρ r)) S.q := by
        refine final_mono S.graph hq fun r _ _ => ?_
        rw [← mul_add]
        refine mul_le_mul' le_rfl ((size_mono N fun y hy => ?_).trans (size_union N _ _))
        exact (sound_compl (mem_ball.mp hy.1) hy.2).symm
    _ ≤ ENNReal.ofReal ((B+32^3*C₁) * ((2:ℝ)^u)^(-c₁*(1/2))) * inflow S v σ +
        ENNReal.ofReal ((B+32^3*C) * ((2:ℝ)^u)^(-c₂*(1/2))) * inflow S v σ := by
        rw [final_add S.graph (X := fun r => tally L S.q r * N.size (coarse S v (ring S i) ρ r))
          (ht.mul hc₁)]
        exact add_le_add g₁ g₂
    _ ≤ _ := by
        rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [add_mul (B+32^3*C₁)]
        exact add_le_add (mul_le_mul_of_nonneg_left e₁ (by positivity))
          (mul_le_mul_of_nonneg_left e₂ (by positivity))

theorem shed_mono {S : Arrival} {v j : ℕ} {r s : S.I → ℝ} (h : s ≤ r) :
    shed S v j ρ r ⊆ shed S v j ρ s := fun y hy => ⟨hy.1,fun hn => hy.2 (by
  have h₁ (Q : S.I → Finset S.I) (hs : y ∈ good S.graph Q S.q s) : y ∈ good S.graph Q S.q r := by
    by_contra hb
    have := bad_mono S.graph h (show y ∈ bad S.graph Q S.q r by rw [← bad_compl]; exact hb)
    rw [← bad_compl] at this
    exact this hs
  exact ⟨h₁ _ hn.1,h₁ _ hn.2⟩)⟩

/-- The mean relative volume of the sites which are not sound, after a prefix. -/
theorem shed_mean (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ l, Windows l ρ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v i u : ℕ) (h : Fit ν p A M S v), 2*l.length ≤ v →
        i + u = v → 4 ≤ u →
          2*(2:ℝ)^i < (16-ρ)*2^v → ∀ σ : S.I → ℝ≥0∞, Long.Cone.Order.mass S.graph σ
            (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
              (fun u r => (medium hν v S h.ready.nonneg).size (shed S v i ρ r) *
                leg S.graph (onPanel S v) u r) S.q ≤
            ENNReal.ofReal (K * ((2:ℝ)^u)^(-γ)) * inflow S v σ := by
  obtain ⟨γ,hγ,hγ',h⟩ := shed_final (p := p) (A := A) hν hp hp' hM hρ hA
  refine ⟨γ,hγ,hγ',fun l hl => ?_⟩
  obtain ⟨K,hK,hk⟩ := h l hl
  refine ⟨K,hK,fun S v i u h hlv hiu hu hin σ => le_trans ?_ (hk S v i u h hlv hiu hu hin σ)⟩
  exact mass_final S.graph h.ready.nonneg fun r s _ hs _ => size_mono _ (shed_mono hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
