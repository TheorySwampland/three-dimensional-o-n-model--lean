module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Crate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Followed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodFinal

/-! The local inputs at arrival states and on arbitrarily large balls. The only remaining input is the calm of the marked time, for local windows in large free boxes and for the ways at arrival states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Relative
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Forked)
open NearLeg (width)
open Harmonic (Limit.Joint)
open Qualification (amplitude amplitude_pos)
open Long.Profile (Selected)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Critical.Spacing → SpinConfiguration 2 → SpinField.Field 2} {η α p ρ C₁ : ℝ} {M : ℕ}
  {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {S : ℕ → Arrival}


/-- The marked time between two local windows is calm in free boxes which obey the demand r. -/
def Still (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (𝒰 : Filter ℕ) (r : Demand) : Prop :=
  ∀ (Λ : ℕ → Finset Site) (o : ∀ i, ↥(Λ i)), (∀ i, r (v i) 0 (Λ i)) → ∀ ρ κ f, Window κ ρ → Window f ρ →
    Calm 𝒰 (media hν v (fun i => full (crate (Λ i) (o i))) fun _ => full_nonneg _) ρ
      (fun i => (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).spot κ)
        fun i => (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).raw f

/-- The ways at arrival states are calm: between local windows, and between the active vertex and a local window. -/
structure Ways (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival) (hq : ∀ i, 0 ≤ (S i).q) (𝒰 : Filter ℕ) (ρ : ℝ) : Prop where
  middle : ∀ κ f, Window κ ρ → Window f ρ → Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).spot κ) fun i => (media hν v S hq i).raw f
  ahead : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (source hν v S hq) fun i => (media hν v S hq i).raw f
  behind : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).raw f) (source hν v S hq)

/-- Calm ways in free boxes give bounded starts, since the loads are bounded by moments of the time. -/
theorem easy_of_still (hν : IsFreeBoundaryState betaChi ν) {r s : Demand} (h : Still hν v 𝒰 r) {C : ℕ → ℕ → ℕ → ℝ}
    (hs : ∀ Λ : ℕ → Finset Site, (∀ i, s (v i) 0 (Λ i)) → ∀ K L m, ∀ᶠ i in (𝒰:Filter ℕ), Timely ν C K L m (v i) 0 (Λ i)) :
    Easy hν v 𝒰 fun v o Λ => r v o Λ ∧ s v o Λ := fun Λ o hΛ _ κ hκ =>
  .of_calm (fun l f hl hf => crate_load hν o (hs Λ fun i => (hΛ i).2) hκ l f hl hf)
    (fun f hf => h Λ o (fun i => (hΛ i).1) _ κ f hκ hf) fun f hf => (h Λ o (fun i => (hΛ i).1) _ f κ hf hκ).spots

/-- Calm ways between local windows give bounded starts at arrival states. -/
theorem start_state (hj : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i))) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C₁*amplitude ν (2^(v i))) (hρ : ρ < 16)
    (h : ∀ κ f, Window κ ρ → Window f ρ → Calm 𝒰 (media hj.free v S fun i => (hS i).intact.nonneg) ρ
      (fun i => (media hj.free v S (fun i => (hS i).intact.nonneg) i).spot κ) fun i => (media hj.free v S (fun i => (hS i).intact.nonneg) i).raw f)
    {κ : Space → ℝ} (hκ : Window κ ρ) : Start 𝒰 (media hj.free v S fun i => (hS i).intact.nonneg) ρ
      fun i => (media hj.free v S (fun i => (hS i).intact.nonneg) i).spot κ := by
  have hν := hj.free
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left h𝒰
  set D := Harmonic.Volume.mass ν atTop v 1+1
  refine .of_calm (fun l f hl hf => ?_) (fun f hf => h κ f hκ hf) fun f hf => (h f κ hf hκ).spots
  obtain ⟨K,hK,hk⟩ := spot_bounded (p := p) hν hp hp' hM hρ hC₁ hl hκ D
  obtain ⟨B,_,hb⟩ := Order.Window.bounded hf
  refine ⟨ENNReal.ofReal B*K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
  filter_upwards [hw,hmass.eventually (gt_mem_nhds (lt_add_one _))] with i h₁ h₂
  exact (load_scale (S i).graph (hS i).intact.nonneg (raw_panel hρ hf hb)).trans
    (mul_le_mul_right (hk (S i) (v i) (hS i) (hpr i) h₁ ((div_lt_iff₀ (mul_pos (by positivity) (Harmonic.Pair.positive hν .magnetic _))).mp h₂).le) _)

/-- The complete local input on balls of any radius, along free boxes with full radii. -/
theorem whole_of_easy (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : World ν η 𝒰 v) (hα : 0 < α) (hT : Forked ν 𝒰 v α)
    {r : Demand} (hr : r.Ample) (hE : Easy hj.free v 𝒰 r) {C : ℕ → ℕ → ℕ → ℝ} {o : ℕ → ℕ → ℕ}
    (hs : ∀ Λ : ℕ → Finset Site, (∀ i, r (v i) 0 (Λ i)) → (∀ K L m, ∀ᶠ i in (𝒰:Filter ℕ), Timely ν C K L m (v i) 0 (Λ i)) ∧
      ∀ K L N, ∃ j₀, ∀ j ≥ j₀, ∀ᶠ i in (𝒰:Filter ℕ), Grained ν o K L j N (v i) 0 (Λ i)) : Whole (clean (green ν v)) α := by
  intro R
  have hν := hj.free
  let R₀ := max R 0
  let ρ := R₀+1
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hρ : R₀ < ρ := lt_add_one R₀
  have hbox (i : ℕ) : ∃ Λ : Finset Site, Faithful ν (v i) 0 Λ ∧ r (v i) 0 Λ ∧ (0:Site) ∈ Λ :=
    ((faithful_ample hν (v i) 0).and ((hr (v i) 0).and (eventually_ge_atTop {(0:Site)}))).exists.imp
      fun Λ h => ⟨h.1,h.2.1,Finset.singleton_subset_iff.mp h.2.2⟩
  choose Λ q₁ q₂ q₃ using hbox
  let z (i : ℕ) : ↥(Λ i) := ⟨0,q₃ i⟩
  let S (i : ℕ) : Arrival := full (crate (Λ i) (z i))
  have hSt (κ : Space → ℝ) (hκ : Window κ ρ) := hE Λ z q₂ ρ κ hκ
  have hF : Flat 𝒰 (media hν v S fun _ => full_nonneg _) (clean (green ν v)) α ρ :=
    flat_full (S := fun i => crate (Λ i) (z i)) hj W.pos W.small h𝒰 W hT q₁ ρ
  obtain ⟨C₀,hC₀⟩ := shells_bound hj h𝒰 W hα hT hr hE hR₀ hρ
  have hsh := hC₀ S q₁ (fun _ => full_nonneg _) (fun _ => le_rfl) (fun ρ₁ hρ₁ => crate_sparse hν z (hs Λ q₂).1 (hs Λ q₂).2 hρ₁.le) hF hSt
  obtain ⟨κ,hκ⟩ := exists_base (hR₀.trans_lt hρ)
  refine ⟨𝒰,media hν v S fun _ => full_nonneg _,C₀,ρ,κ,(le_max_left R 0).trans_lt hρ,hκ,hF,hSt,fun κ h hκ hh => ?_⟩
  exact hsh κ h hκ (Order.Window.mono hh (le_max_left _ _))

/-- All local inputs are supplied once the marked time is calm. -/
theorem supplied_of_calm_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν) (hscope : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8)
    (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) {B : ℕ} (hB : Bridge.Prediction.Shrink ν B) (hBM : B*16 ≤ M) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i : ℕ in atTop, P i → width ν p i ≤ C₁*amplitude ν (2^i))
    (hfree : ∃ r : Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v → (∀ᶠ i in atTop, P (v i)) → ∀ 𝒰 : Ultrafilter ℕ, (𝒰:Filter ℕ) ≤ atTop → Still hν v 𝒰 r)
    (hstate : ∃ r : Demand, r.Ample ∧ ∃ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v → (∀ᶠ i in atTop, P (v i)) → ∀ 𝒰 : Ultrafilter ℕ, (𝒰:Filter ℕ) ≤ atTop →
      ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)), (∀ i, (S i).Wide r (v i)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (S i).Small ν p (v i) ε) → Ways hν v S (fun i => (hS i).intact.nonneg) 𝒰 ρ) :
    SuppliedOn hν η M p P := by
  obtain ⟨r₁,hr₁,hfree⟩ := hfree
  obtain ⟨r₂,hr₂,ρ,hρ,hρ',hstate⟩ := hstate
  obtain ⟨r₃,C,o,hr₃,_,hcrate⟩ := exists_crates_on hν hscope hη hη'
  refine ⟨fun v o Λ => Faithful ν v o Λ ∧ r₂ v o Λ,(faithful_ample hν).and hr₂,fun v hj hv 𝒰 h𝒰 S hS hwd hsm => ?_⟩
  have hj' : Limit.Joint ν η (𝒰:Filter ℕ) v := hj.restrict (h := id) (tendsto_id'.mpr h𝒰)
  have W : World ν η 𝒰 v := .of_scope hj' hscope (hv.filter_mono h𝒰) hη hη'
  obtain ⟨α,hα,hT⟩ := Local.exists_fork W
  have hr : Demand.Ample fun v o Λ => r₁ v o Λ ∧ r₃ v o Λ := hr₁.and hr₃
  have hE : Easy hν v 𝒰 fun v o Λ => r₁ v o Λ ∧ r₃ v o Λ := easy_of_still hν (hfree v hj hv 𝒰 h𝒰) fun Λ hΛ => (hcrate v 𝒰 hj hv h𝒰 Λ hΛ).1
  have hwi : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C₁*amplitude ν (2^(v i)) := by
    filter_upwards [h𝒰 (hj.grows.eventually hw),h𝒰 hv] with i i₁ i₂ using i₁ i₂
  have hpr (i : ℕ) : Pristine ν (S i).q ((S i).panel (v i)) := ((hS i).intact.frame hB hν hBM).2
  have hf : ∀ i, (S i).Wide (Faithful ν) (v i) := fun i => (hwd i).1
  have hc := hstate v hj hv 𝒰 h𝒰 S hS (fun i => (hwd i).2) hsm
  have hflat := flat_arrival hj hη hη' h𝒰 W hT hf hS hρ' hC₁ hwi hsm
  have hst (κ : Space → ℝ) (hκ : Window κ ρ) := start_state hj hη.le h𝒰 hp hp' hM hS hpr hC₁ hwi hρ' hc.middle hκ
  obtain ⟨C₀,hC₀⟩ := shells_bound hj h𝒰 W hα hT hr hE (show (0:ℝ) ≤ 8 by norm_num) hρ
  have hsh := hC₀ S hf (fun i => (hS i).intact.nonneg) (fun i => (hS i).intact.upper)
    (fun ρ₁ hρ₁ => sparse_state hj hη.le h𝒰 hp hp' hM hS hpr hC₁ hwi hρ₁ hρ' hst) hflat hst
  exact ⟨α,hα,whole_of_easy hj h𝒰 W hα hT hr hE fun Λ hΛ => hcrate v 𝒰 hj hv h𝒰 Λ fun i => (hΛ i).2,
    free_formula hj hη hη' h𝒰 W hα hT,C₀,ρ,hρ,hρ',hflat,hsh,hc.middle,hc.ahead,hc.behind⟩

theorem supplied_of_calm (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F) (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8)
    (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) {B : ℕ} (hB : Bridge.Prediction.Shrink ν B) (hBM : B*16 ≤ M) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i : ℕ in atTop, Selected ν η i → width ν p i ≤ C₁*amplitude ν (2^i))
    (hfree : ∃ r : Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v → ∀ 𝒰 : Ultrafilter ℕ, (𝒰:Filter ℕ) ≤ atTop → Still hν v 𝒰 r)
    (hstate : ∃ r : Demand, r.Ample ∧ ∃ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v → ∀ 𝒰 : Ultrafilter ℕ, (𝒰:Filter ℕ) ≤ atTop →
      ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)), (∀ i, (S i).Wide r (v i)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (S i).Small ν p (v i) ε) → Ways hν v S (fun i => (hS i).intact.nonneg) 𝒰 ρ) :
    Supplied hν η M p :=
  by
    obtain ⟨r₁,hr₁,h₁⟩ := hfree
    obtain ⟨r₂,hr₂,ρ,hρ,hρ',h₂⟩ := hstate
    obtain ⟨d,hd,hD⟩ := supplied_of_calm_on hν
      (Long.Profile.Scope.of_vanishing hν hF hW hη hη') hη hη' hp hp' hM hB hBM hC₁ hw
      ⟨r₁,hr₁,fun v hj _ => h₁ v hj⟩ ⟨r₂,hr₂,ρ,hρ,hρ',fun v hj _ => h₂ v hj⟩
    exact ⟨d,hd,fun v hj => hD v hj hj.selected⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
