module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Grain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Shortage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Free

/-! Supplying the local conditions at arrival on a finite graph.
Free boxes are still used to test the limiting field. The actual
arrival states only need their chart, local signal comparisons
and the vanishing damage along the selected scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter NonGaussian Bridge
open Long.Cone
open Long.Cone.State (Window Demand)
open Long.Cone.Order (Start load_scale)
open Long.Cone.Local (Easy easy_of_still exists_crates_on whole_of_easy free_formula)
open Bridge.Chain.Local (World)
open Relative.Probe (frame)
open NearLeg (width)
open Harmonic (Limit.Joint)
open Qualification (amplitude)
open Height.Wave (Space)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η p ρ C₁ : ℝ} {M : ℕ}
  {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {S : ℕ → Arrival} {P : ℕ → Prop}

/-- Fixed-scale tests for the actual graph. -/
def request (ν : ProbabilityMeasure (SpinConfiguration 2))
    (δ : ℕ → ℝ) : Arrival.Demand := fun n S =>
  S.Bounds ν n ∧ Legs ν n S ∧ Interior ν S n (δ n) ∧
    S.Wide (Retain.Calm.shortageDemand ν) n

theorem request_of_strong {n : ℕ} {T : Arrival} {δ : ℕ → ℝ} (hM : 16 ≤ M)
    (hs : T.Ready M n) (hb : T.Bounds ν n) (hl : Legs ν n T)
    (hp : Weak.Strong ν (Relative.Weak.State.ofGraph T.graph 1 T.P)
      (frame T.o n) (δ n)) (hq : T.Wide (Retain.Calm.shortageDemand ν) n) :
    T.Wide (request ν δ) n := by
  refine ⟨hb,hl,Mark.interior_of_lower (Mark.weaken_approx hp hs.upper)
    (fun x hx => hs.clock x (Arrival.panel_subset hM hx)) ?_,hq⟩
  have hr (x : Site) (hx : x ∈ frame T.o n) := hs.right x (Arrival.panel_subset hM hx)
  have hm (x : Site) (hx : x ∈ frame T.o n) : T.P x ∈ T.panel n :=
    Arrival.mem_panel.mpr (by rwa [hr x hx])
  intro x hx y hy
  simpa only [hr x hx,hr y hy] using hb.lower _ (hm x hx) _ (hm y hy)

/-- Calm ways between local windows give bounded starts at arrival states. -/
theorem start_state (hj : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (hpr : ∀ i, Interior ν (S i) (v i) (allowance hj.free hp hp' (v i))) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C₁*amplitude ν (2^(v i))) (hρ : ρ < 16)
    (h : ∀ κ f, Window κ ρ → Window f ρ → Long.Cone.Order.Calm 𝒰 (Arrival.media hj.free v S fun i => (hS i).nonneg) ρ
      (fun i => (Arrival.media hj.free v S (fun i => (hS i).nonneg) i).spot κ) fun i => (Arrival.media hj.free v S (fun i => (hS i).nonneg) i).raw f)
    {κ : Space → ℝ} (hκ : Window κ ρ) : Start 𝒰 (Arrival.media hj.free v S fun i => (hS i).nonneg) ρ
      fun i => (Arrival.media hj.free v S (fun i => (hS i).nonneg) i).spot κ := by
  have hν := hj.free
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left h𝒰
  set D := Harmonic.Volume.mass ν atTop v 1+1
  refine .of_calm (fun l f hl hf => ?_) (fun f hf => h κ f hκ hf) fun f hf => (h f κ hf hκ).spots
  obtain ⟨K,hK,hk⟩ := spot_bounded (p := p) hν hp hp' hM hρ hC₁ hl hκ D
  obtain ⟨B,_,hb⟩ := Order.Window.bounded hf
  refine ⟨ENNReal.ofReal B*K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
  filter_upwards [hw,hmass.eventually (gt_mem_nhds (lt_add_one _)),
      h𝒰 (hj.grows.eventually (eventually_ge_atTop l.length))] with i h₁ h₂ hlen
  exact (load_scale (S i).graph (hS i).nonneg (Arrival.raw_panel (S := S i) (v := v i) hρ hf hb)).trans
    (mul_le_mul_right (hk (S i) (v i) (hS i) (hpr i) hlen h₁ ((div_lt_iff₀ (mul_pos (by positivity) (Harmonic.Pair.positive hν .magnetic _))).mp h₂).le) _)

/-- Local arrival data are supplied with one tolerance at each scale.
The tolerance is independent of the shape of the finite graph. -/
theorem supplied_of_calm_on (hν : IsFreeBoundaryState betaChi ν)
    (hscope : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8)
    (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i : ℕ in atTop, P i → width ν p i ≤ C₁ * amplitude ν (2^i))
    (hstate : ∃ r : ℕ → ℝ, (∀ v, 0 < r v) ∧ ∃ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧
      ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v → (∀ᶠ i in atTop, P (v i)) →
        ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
          ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)),
            (∀ i, (S i).Bounds ν (v i)) → (∀ i, Interior ν (S i) (v i) (r (v i))) →
            Retain.Calm.Shortage ν v S 𝒰 →
            (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν p (v i) ε) →
              Ways hν v S (fun i => (hS i).nonneg) 𝒰 ρ) :
    ∃ δ : ℕ → ℝ, (∀ v, 0 < δ v) ∧ (∀ v, δ v ≤ allowance hν hp hp' v) ∧
      Arrival.SuppliedOn hν η M p (request ν δ) P := by
  obtain ⟨r₁,hr₁,hfree⟩ := Long.Cone.Calm.still_free_on hν hscope hη
  obtain ⟨r₂,hr₂,ρ,hρ,hρ',hstate⟩ := hstate
  obtain ⟨r₃,C,o,hr₃,_,hcrate⟩ := exists_crates_on hν hscope hη hη'
  obtain ⟨m,D,r₄,hm,hg,hD,hr₄,hgrain⟩ := exists_grain hν hp hp'
  let δ (n : ℕ) := min (allowance hν hp hp' n) (min (r₂ n) (min (r₄ n) (pathTolerance ν n)))
  have hδ (n : ℕ) : 0 < δ n := lt_min (allowance_pos hν hp hp' n)
    (lt_min (hr₂ n) (lt_min (hr₄ n) (pathTolerance_pos hν n)))
  refine ⟨δ,hδ,fun _ => min_le_left _ _,?_⟩
  intro v hj hv 𝒰 h𝒰 S hS hwd hsm
  have hj' : Limit.Joint ν η (𝒰:Filter ℕ) v := hj.restrict (h := id) (tendsto_id'.mpr h𝒰)
  have W : World ν η 𝒰 v := .of_scope hj' hscope (hv.filter_mono h𝒰) hη hη'
  obtain ⟨α,hα,hT⟩ := Bridge.Chain.Local.exists_fork W
  have hr : Demand.Ample fun v o Λ => r₁ v o Λ ∧ r₃ v o Λ := hr₁.and hr₃
  have hE : Easy hν v 𝒰 fun v o Λ => r₁ v o Λ ∧ r₃ v o Λ :=
    easy_of_still hν (hfree v hj hv 𝒰 h𝒰) fun Λ hΛ => (hcrate v 𝒰 hj hv h𝒰 Λ hΛ).1
  have hwi : ∀ᶠ i in (𝒰 : Filter ℕ), width ν p (v i) ≤ C₁ * amplitude ν (2^(v i)) := by
    filter_upwards [h𝒰 (hj.grows.eventually hw),h𝒰 hv] with i i₁ i₂ using i₁ i₂
  have hB (i : ℕ) : (S i).Bounds ν (v i) := (hwd i).1
  have hL (i : ℕ) : Legs ν (v i) (S i) := (hwd i).2.1
  have hpr (i : ℕ) {e : ℝ} (he : δ (v i) ≤ e) : Interior ν (S i) (v i) e :=
    ((hwd i).2.2.1).mono (hδ _) he
  have hshort : Retain.Calm.Shortage ν v S 𝒰 :=
    Retain.Calm.shortage hν hscope.quiet (hj.grows.mono_left h𝒰) (hv.filter_mono h𝒰) hM hS
      (fun i => (hwd i).2.2.2)
  have hc := hstate v hj hv 𝒰 h𝒰 S hS hB
    (fun i => hpr i ((min_le_right _ _).trans (min_le_left _ _))) hshort hsm
  have hflat := flat_arrival hj hη hη' h𝒰 W hT hL hM hS hρ' hC₁ hwi hsm
  have hst (κ : Space → ℝ) (hκ : Window κ ρ) :=
    start_state hj hη.le h𝒰 hp hp' hM hS (fun i => hpr i (min_le_left _ _))
      hC₁ hwi hρ' hc.middle hκ
  have hcmp (i : ℕ) : Compared ν ρ (v i) (S i) :=
    ⟨(hS i).mono hM,hρ',(hpr i ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))).toStrong⟩
  have hg' (i : ℕ) : Grain ν p m D (S i) (v i) :=
    hgrain _ _ ((hS i).mono hM) (hpr i ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨C₀,hC₀⟩ := shells_bound hj h𝒰 W hα hT (show (0:ℝ) ≤ 8 by norm_num) hρ
  have hsh := hC₀ (Arrival.media hν v S fun i => (hS i).nonneg)
    (fun ρ₁ hρ₁ => pair_upper hj hη hη' h𝒰 W hα.le hT hr hE hcmp (fun i => (hS i).nonneg)
      (sparse_state hj hη.le h𝒰 hp hp' hM hS hB hm hg hD hg' hC₁ hwi hρ₁ hρ' hst)
      hflat hst) hflat hst
  exact ⟨α,hα,whole_of_easy hj h𝒰 W hα hT hr hE fun Λ hΛ =>
    hcrate v 𝒰 hj hv h𝒰 Λ fun i => (hΛ i).2,free_formula hj hη hη' h𝒰 W hα hT,
    C₀,ρ,hρ,hρ',hflat,hsh,hc.middle,hc.ahead,hc.behind⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
