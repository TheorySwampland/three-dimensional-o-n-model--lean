module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Identify

/-! The limiting clock law on finite graphs. The graph need only
agree with the lattice on the intact chart, and its local comparisons
may have a positive error depending on the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Threshold
open Long.Cone.Order (Start clean load_scale clean_potential bridged_congr bridged regular)
open NearLeg (width)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η p C : ℝ} {M : ℕ}
  {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Ultrafilter ℕ} {G : Space → ℝ}
  {C₀ α ρ : ℝ} {r : Demand} {P : ℕ → Prop}

theorem Central.nested {hν : IsFreeBoundaryState betaChi ν} (hS : ∀ i, (S i).Ready M (v i))
    (h : Central hν v S (fun i => (hS i).nonneg) 𝒰 G C₀ α ρ)
    (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16)
    (hpr : ∀ᶠ i in (𝒰 : Filter ℕ),
      Retain.Local.Interior ν (S i) (v i) (Retain.Local.allowance hν hp hp' (v i)))
    (hC : 0 ≤ C)
    (hw : ∀ᶠ i in (𝒰 : Filter ℕ), width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i))) :
    Long.Cone.Order.Local 𝒰 (media hν v S fun i => (hS i).nonneg) G C₀ α 8 ρ ∧
      Start 𝒰 (media hν v S fun i => (hS i).nonneg) ρ
        (source hν v S fun i => (hS i).nonneg) := by
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
  set D := Harmonic.Volume.mass ν atTop v 1 + 1
  have hbox : ∀ᶠ i in (𝒰 : Filter ℕ), boxSum ν (2^(v i)) ≤
      D * (((2:ℝ)^(v i))^3 * axial ν (2^(v i))) := by
    filter_upwards [hmass.eventually (gt_mem_nhds (lt_add_one _))] with i hi
    exact ((div_lt_iff₀ (mul_pos (by positivity) (Harmonic.Pair.positive hν .magnetic _))).mp hi).le
  constructor
  · refine ⟨h.flat,fun κ hκ => .of_calm (fun l f hl hf => ?_) (fun f hf => h.middle κ f hκ hf)
      fun f hf => (h.middle f κ hf hκ).spots,h.shells⟩
    obtain ⟨K,hK,hk⟩ := Retain.Local.spot_bounded (p := p) hν hp hp' hM hρ hC hl hκ D
    obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hf
    refine ⟨ENNReal.ofReal B * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
    filter_upwards [hw,hbox,hpr,hu (hj.grows.eventually_ge_atTop l.length)] with i h₁ h₂ hi hlv
    exact (load_scale (S i).graph (hS i).nonneg (raw_panel hρ hf hb)).trans
      (mul_le_mul_right (hk (S i) (v i) (hS i) hi hlv h₁ h₂) _)
  · refine .of_calm (fun l f hl hf => ?_) h.ahead h.behind
    obtain ⟨K,hK,hk⟩ := Retain.Local.source_bounded (p := p) hν hp hp' hM hρ hC hl
    obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hf
    refine ⟨ENNReal.ofReal B * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
    filter_upwards [hw,hpr,hu (hj.grows.eventually_ge_atTop l.length)] with i h₁ hi hlv
    exact (load_scale (S i).graph (hS i).nonneg (raw_panel hρ hf hb)).trans
      (mul_le_mul_right (hk (S i) (v i) (hS i) hi hlv h₁) _)

theorem SuppliedOn.mono {hν : IsFreeBoundaryState betaChi ν} {s : Demand}
    (h : SuppliedOn hν η M p r P) (hs : ∀ v S, s v S → r v S) :
    SuppliedOn hν η M p s P :=
  fun v hj hv u hu S hS hw => h v hj hv u hu S hS (fun i => hs _ _ (hw i))

theorem limit_on (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hη' : η < 1/8)
    (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hC : 0 ≤ C)
    (hw : ∀ᶠ i : ℕ in atTop, P i → width ν p i ≤ C * Qualification.amplitude ν (2^i))
    (hb : ∀ᶠ i : ℕ in atTop, P i → ∀ S : Arrival, S.Ready M i → S.Wide r i → S.Bounds ν i)
    (hi : ∀ᶠ i : ℕ in atTop, P i → ∀ S : Arrival, S.Ready M i → S.Wide r i →
      Retain.Local.Interior ν S i (Retain.Local.allowance hν hp hp' i))
    (hs : SuppliedOn hν η M p r P) : LimitOn ν η M p r P := by
  intro v hj hv 𝒰 hu S hS hwd he
  obtain ⟨α,hα,hwh,hfree,C₀,ρ,hρ,hρ',hc⟩ := hs v hj hv 𝒰 hu S hS hwd he
  have hG := regular hj hη hη'
  have hwi : ∀ᶠ i in (𝒰 : Filter ℕ), width ν p (v i) ≤
      C * Qualification.amplitude ν (2^(v i)) := by
    filter_upwards [hu (hj.grows.eventually hw),hu hv] with i h₁ h₂ using h₁ h₂
  have hpr : ∀ᶠ i in (𝒰 : Filter ℕ),
      Retain.Local.Interior ν (S i) (v i) (Retain.Local.allowance hν hp hp' (v i)) := by
    filter_upwards [hu (hj.grows.eventually hi),hu hv] with i h₁ h₂ using h₁ h₂ _ (hS i) (hwd i)
  have hX : ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Bounds ν (v i) := by
    filter_upwards [hu (hj.grows.eventually hb),hu hv] with i h₁ h₂ using h₁ h₂ _ (hS i) (hwd i)
  obtain ⟨hloc,hsrc⟩ := hc.nested hS hj hη.le hu hp hp' hM hρ' hpr hC hwi
  obtain ⟨h₀,hh₀⟩ := ended (𝒰 := 𝒰) hν hS
  obtain ⟨k,hk⟩ := carried hν (fun i => (hS i).nonneg) (fun i => (hS i).row_pos) hG hα hρ hloc hsrc
  have hI := inner_formula hν (fun i => (hS i).nonneg) hG hα hρ hloc
  have hres := restricted hj hη hη' hα hM hu hS hX hh₀ hk hfree hI
  have : IsFiniteMeasure h₀ := ⟨hh₀.1.trans_lt ENNReal.one_lt_top⟩
  exact ⟨α,hα,bridged_congr (clean_potential _ α) (bridged hG hα.le hwh),h₀,hh₀.1,
    fun _ _ hf hw j => moments (Close.dress hj hη hη' hα) hν hM hS hh₀ (carries_of_ball hk hres) hf hw j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
