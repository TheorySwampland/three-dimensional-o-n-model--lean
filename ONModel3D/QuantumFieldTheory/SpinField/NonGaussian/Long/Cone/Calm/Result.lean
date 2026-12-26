module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Dark
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Result

/-! The ways at arrival states are calm. The estimate for chosen sets holds between two local windows,
from the active vertex to a local window, and from a local window to the active vertex. The loss of
the local readings vanishes in all three cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Threshold (axial_pos)
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine)
open NearLeg (width)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A η C : ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2} {P : ℕ → Prop} {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

/-- The estimate for chosen sets, from a local window to the active vertex. -/
private theorem chosen_back_of_record (hν : IsFreeBoundaryState betaChi ν) (hrec : Recorded ν P)
    (hv : ∀ᶠ i in atTop, P (v i)) (hj : Harmonic.Limit.Joint ν η atTop v) (hu : 𝒰 ≤ atTop)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hS : ∀ i, (S i).Ready M (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i))) {f : Space → ℝ} (hf : Window f ρ) :
    Chosen 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw f)
        (source hν v S fun i => (hS i).intact.nonneg) := by
  intro l φ hl hφ ε hε
  obtain ⟨p,A,hp,hp',hA,hrec⟩ := hrec
  obtain ⟨B,hB,hb⟩ := Window.bounded hf
  let e : ℝ≥0∞ := min ε 1/3
  have he : e ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(lt_min (pos_iff_ne_zero.mpr hε) one_pos).ne',by simp⟩
  have he' : e ≠ ⊤ := (ENNReal.div_lt_top (min_lt_of_right_lt ENNReal.one_lt_top).ne (by simp)).ne
  have h₀ := ENNReal.toReal_pos he he'
  obtain ⟨w,v₁,hw,hd⟩ := dark_part (p := p) (A := A) hν hp hp' hM hρ hA hl hφ hB.le h₀
  obtain ⟨C,v₂,hC,hc⟩ := settle_far (p := p) (A := A) hν hp hp' hM hρ hA hl hφ hB.le hw h₀
  refine ⟨e/(ENNReal.ofReal C+1),ENNReal.div_ne_zero.mpr ⟨he,by simp⟩,?_⟩
  filter_upwards [hu (hj.grows.eventually hrec),hu hv,hu (hj.grows.eventually
    (eventually_ge_atTop (max v₁ v₂)))] with i h₁ h₂ h₃ B' hB' hball hm
  obtain ⟨hr,h3⟩ := h₁ h₂
  have hfit : Fit ν p A M (S i) (v i) := ⟨hS i,hpr i,hr,h3⟩
  have hq := (hS i).intact.nonneg
  have hσ := raw_panel (S := S i) (v := v i) hρ hf hb
  let P (r : ↥(S i).box → ℝ) : Set ↥(S i).box := B' r ∩ light ν (S i) (v i) ρ w
  have hP : Seen P := fun y => (hB' y).inter (MeasurableSet.const _)
  have g₁ := hc (S i) (v i) hfit ((le_max_right _ _).trans h₃) _ hσ P hP fun r x hx => hx.2
  have g₂ := hd (S i) (v i) hfit ((le_max_left _ _).trans h₃) _ hσ
  have g₃ : mass (S i).graph ((media hν v S (fun i => (hS i).intact.nonneg) i).raw f)
      (l.map (media hν v S (fun i => (hS i).intact.nonneg) i).mark : List (↥(S i).box → ℝ≥0∞))
        (fun u r => (medium hν (v i) (S i) hq).size (P r) *
          leg (S i).graph (fun x => ENNReal.ofReal (active (v i) (S i) x)) u r) (S i).q ≤
      e/(ENNReal.ofReal C+1) := by
    refine (mass_mono (S i).graph hq fun u r _ _ => ?_).trans hm
    exact mul_le_mul' (size_mono _ Set.inter_subset_left) le_rfl
  refine (part_cover (S i).graph hq (P := P) (Q := fun _ => dark ν (S i) (v i) ρ w) hP fun r x hx => ?_).trans ?_
  · by_cases hx' : x ∈ light ν (S i) (v i) ρ w
    · exact .inl ⟨hx,hx'⟩
    · exact .inr ⟨mem_ball.mpr (hball r x hx),hx'⟩
  refine (add_le_add g₁ g₂).trans ?_
  rw [ENNReal.ofReal_toReal he']
  have g₄ : ENNReal.ofReal C * (e/(ENNReal.ofReal C+1)) ≤ e := by
    rw [mul_comm]
    exact (mul_le_mul' le_rfl le_self_add).trans (ENNReal.div_mul_cancel (by simp) (by simp)).le
  calc _ ≤ e + e + e := add_le_add (add_le_add le_rfl ((mul_le_mul' le_rfl g₃).trans g₄)) le_rfl
    _ = min ε 1 := ENNReal.add_thirds _
    _ ≤ ε := min_le_left _ _

theorem chosen_back_on (hν : IsFreeBoundaryState betaChi ν) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in atTop, P (v i)) (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hS : ∀ i, (S i).Ready M (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i))) {f : Space → ℝ} (hf : Window f ρ) :
    Chosen 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw f)
        (source hν v S fun i => (hS i).intact.nonneg) :=
  chosen_back_of_record hν (exists_record_on hν hw hη) hv hj hu hM hρ hS hpr hf

theorem chosen_back (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hS : ∀ i, (S i).Ready M (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i))) {f : Space → ℝ} (hf : Window f ρ) :
    Chosen 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw f)
        (source hν v S fun i => (hS i).intact.nonneg) :=
  chosen_back_of_record hν (P := Long.Profile.Selected ν η) (exists_record hν hF hW hη)
    hj.selected hj hu hM hρ hS hpr hf

/-- The ways at arrival states are calm along the specified scales. -/
theorem ways_state_on (hν : IsFreeBoundaryState betaChi ν) (hw : Long.Profile.Scope ν η P)
    (hη : 0 < η) (_hη' : η < 1/8) (hp : 0 ≤ p) (hp' : p < 3) (hC : 0 ≤ C) (hM : 16 ≤ M) {B : ℕ}
    (hB : Bridge.Prediction.Shrink ν B) (hBM : B*16 ≤ M)
    (hwidth : ∀ᶠ i : ℕ in atTop, P i →
      width ν p i ≤ C * Qualification.amplitude ν (2^i)) :
    ∃ r : State.Demand, r.Ample ∧ ∃ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧ ∀ v : ℕ → ℕ,
      Harmonic.Limit.Joint ν η atTop v → (∀ᶠ i in atTop, P (v i)) →
        ∀ 𝒰 : Ultrafilter ℕ, (𝒰:Filter ℕ) ≤ atTop →
        ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)), (∀ i, (S i).Wide r (v i)) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (S i).Small ν p (v i) ε) →
            Local.Ways hν v S (fun i => (hS i).intact.nonneg) 𝒰 ρ := by
  obtain ⟨r,hr,hs⟩ := exists_demand_on hν hw.quiet
  have hρ : (9:ℝ) < 16 := by norm_num
  refine ⟨r,hr,9,by norm_num,hρ,fun v hj hv 𝒰 hu S hS hwd he => ?_⟩
  have hpr (i : ℕ) : Pristine ν (S i).q ((S i).panel (v i)) := ((hS i).intact.frame hB hν hBM).2
  have hwi : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)) := by
    filter_upwards [hu (hj.grows.eventually hwidth),hu hv] with i h₁ h₂ using h₁ h₂
  have hmass := (Harmonic.Volume.unit_mass hj hη.le).mono_left hu
  refine ⟨fun κ f hκ hf => ?_,fun f hf => ?_,fun f hf => ?_⟩
  · obtain ⟨K,hK,hk⟩ := spot_bounded (p := p) (l := []) hν hp hp' hM hρ hC Windows.nil hκ
      (Harmonic.Volume.mass ν atTop v 1 + 1)
    refine (chosen_local_on hν hw hv hj hη.le hu hM hρ hS hpr hK ?_ hf).calm
      (quiet_local_on hν hj hη.le hu hp hp' hM hρ hC
        (fun ε hε => hu (((hj.grows.eventually (hs 0 ε hε)).and hv).mono
          fun _ hi => hi.1 hi.2)) hS hwd hpr hwi he hκ hf)
    filter_upwards [hwi,hmass.eventually (gt_mem_nhds (lt_add_one _))] with i h₁ h₂
    rw [inflow_load]
    exact hk (S i) (v i) (hS i) (hpr i) h₁
      ((div_lt_iff₀ (mul_pos (by positivity) (axial_pos hν _))).mp h₂).le
  · exact (chosen_local_on hν hw hv hj hη.le hu hM hρ hS hpr ENNReal.one_ne_top
      (.of_forall fun i => (active_inflow (hS i).row_pos).le) hf).calm
        (quiet_ahead hν hj hη.le hu hp hp' hM hρ hC hS hpr hwi he hf)
  · exact (chosen_back_on hν hw hv hj hη.le hu hM hρ hS hpr hf).calm
      (quiet_ahead hν hj hη.le hu hp hp' hM hρ hC hS hpr hwi he hf).reverse

/-- The ways at arrival states are calm. -/
theorem ways_state (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (_ : η < 1/8) (hp : 0 ≤ p) (hp' : p < 3) (hC : 0 ≤ C) (hM : 16 ≤ M) {B : ℕ}
    (hB : Bridge.Prediction.Shrink ν B) (hBM : B*16 ≤ M)
    (hw : ∀ᶠ i : ℕ in atTop, Long.Profile.Selected ν η i →
      width ν p i ≤ C * Qualification.amplitude ν (2^i)) :
    ∃ r : State.Demand, r.Ample ∧ ∃ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧ ∀ v : ℕ → ℕ,
      Harmonic.Limit.Joint ν η atTop v → ∀ 𝒰 : Ultrafilter ℕ, (𝒰:Filter ℕ) ≤ atTop →
        ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)), (∀ i, (S i).Wide r (v i)) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (S i).Small ν p (v i) ε) →
            Local.Ways hν v S (fun i => (hS i).intact.nonneg) 𝒰 ρ := by
  have hη' : η < 1/8 := by assumption
  obtain ⟨r,hr,ρ,hρ,hρ',hs⟩ := ways_state_on hν (Long.Profile.Scope.of_vanishing hν hF hW hη hη')
    hη hη' hp hp' hC hM hB hBM hw
  exact ⟨r,hr,ρ,hρ,hρ',fun v hj => hs v hj hj.selected⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
