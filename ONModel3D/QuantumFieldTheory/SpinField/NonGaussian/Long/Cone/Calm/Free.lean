module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.FreeCalm
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.FreeScale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.FreeUnit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Result

/-! The calm of the marked time between two local windows of any radius in large free boxes. The windows are read at a larger scale, where they lie in the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter
open Bridge Bridge.Chain
open Bridge.Prediction (region Shrink)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open Relative (points)
open Relative.Probe (frame)
open State (Window Arrival Demand place)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local (Still crate full full_nonneg)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
  {η : ℝ} {P : ℕ → Prop}

/-- Every large box around the origin has a vertex outside a given region with a positive row to the panel. -/
theorem eventually_active (M v : ℕ) : ∀ᶠ Λ : Finset Site in atTop, ∃ a : ↥Λ, (crate Λ a).Ready M v := by
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (region (0:Site) (M*2^v))
  filter_upwards [eventually_ge_atTop (region (0:Site) (M*2^v)),eventually_ge_atTop ({0,x} : Finset Site),
    Bridge.Arm.eventually_response_pos QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.betaChi_pos x]
    with Λ h₁ h₂ h₃
  have h0 : (0:Site) ∈ Λ := h₂ (by simp)
  have hxΛ : x ∈ Λ := h₂ (by simp)
  refine ⟨⟨x,hxΛ⟩,⟨h0,h₁,fun _ => zero_le_one,le_rfl,fun _ _ => rfl⟩,hx,?_⟩
  rw [Bridge.freeResponse,dite_eq_left ⟨h0,hxΛ⟩,response_comm] at h₃
  refine h₃.trans_le ?_
  have hp : (⟨0,h0⟩ : ↥Λ) ∈ (crate Λ ⟨x,hxΛ⟩).panel v := by
    refine place_panel (S := crate Λ ⟨x,hxΛ⟩) (R := 0) (by norm_num) ?_
    change ‖place v 0 (0:Site)‖ ≤ 0
    simp [place]
  exact Finset.single_le_sum (f := fun b => response (crate Λ ⟨x,hxΛ⟩).graph (crate Λ ⟨x,hxΛ⟩).q (crate Λ ⟨x,hxΛ⟩).a b)
    (fun b _ => response_nonneg ..) hp

private theorem still_free_of_record (hν : IsFreeBoundaryState betaChi ν)
    (hr : Recorded ν P) (hq : Long.Profile.Quiet ν P) :
    ∃ r : Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v →
      (∀ᶠ i in atTop, P (v i)) → ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
        Still hν v 𝒰 r := by
  classical
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  let M := max 16 (B*16)
  have hM : 16 ≤ M := le_max_left _ _
  have hBM : B*16 ≤ M := le_max_right _ _
  obtain ⟨p,A,hp,hp',hA,hrec⟩ := hr
  obtain ⟨s,hs,hsmall⟩ := exists_demand_on hν hq
  let E (k : ℕ) : Demand := fun v _ Λ => (∃ a : ↥Λ, (crate Λ a).Ready M (v+k)) ∧ s (v+k) 0 Λ
  obtain ⟨r,hr,hall⟩ := Demand.collect E
  refine ⟨r,hr,fun v hj hv 𝒰 hu Λ o hΛ ρ κ f hκ hf => ?_⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (ρ/16) (one_lt_two (α := ℝ))
  have hρ : ρ/2^k < 16 := by
    rw [div_lt_iff₀ (by norm_num)] at hk
    rwa [div_lt_iff₀ (by positivity),mul_comm]
  let a (i : ℕ) : ↥(Λ i) := if h : ∃ a : ↥(Λ i), (crate (Λ i) a).Ready M (v i+k) then h.choose else o i
  have hE : ∀ᶠ i in (𝒰 : Filter ℕ), (crate (Λ i) (a i)).Ready M (v i+k) ∧ s (v i+k) 0 (Λ i) := by
    filter_upwards [hu (hj.grows.eventually (eventually_ge_atTop k))] with i hi
    obtain ⟨h₁,h₂⟩ := hall k (v i) 0 (Λ i) hi (hΛ i) ((eventually_active M (v i+k)).and (hs (v i+k) 0))
    refine ⟨?_,h₂⟩
    simp only [a,dite_eq_left h₁]
    exact h₁.choose_spec
  obtain ⟨c,hc,hc',hlow⟩ := units_lower hj k
  have hgrow : Tendsto (fun i => v i+k) (𝒰 : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun i => Nat.le_add_right (v i) k) hj.grows).mono_left hu
  let S (i : ℕ) : Arrival := full (crate (Λ i) (o i))
  let A' : ℝ := (1+Critical.slidingConstant)*(A/c)
  have hA' : 0 ≤ A' := by
    have := Critical.slidingConstant_pos
    positivity
  refine calm_shift (S := S) hν k (fun i => full_nonneg _) a hκ ?_
  refine calm_full (p := p) (A := A') (S := fun i => seat (S i) (a i)) hν hp hp' hM hρ hA' (fun i => full_nonneg _) (fun _ => rfl) hgrow ?_ ?_
    (shrink_window hκ k) (shrink_window hf k)
  · filter_upwards [hE,hu (hj.grows.eventually hrec),hu hv,hu hlow] with i h₁ h₂ h₃ h₄
    obtain ⟨g₁,g₂⟩ := h₂ h₃
    exact ⟨h₁.1,(h₁.1.intact.frame hB hν hBM).2,record_shift hν hp hc hc' g₁ h₄.1 h₄.2,by omega⟩
  · intro ε hε
    filter_upwards [hE,hu (hj.grows.eventually (hsmall k ε hε)),hu hv] with i h₁ h₂ h₃ D hD
    exact h₂ h₃ (seat (S i) (a i)) h₁.2 D hD

/-- The marked time is calm along any joint sequence of the specified scales. -/
theorem still_free_on (hν : IsFreeBoundaryState betaChi ν) (hw : Long.Profile.Scope ν η P)
    (hη : 0 < η) : ∃ r : Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v →
      (∀ᶠ i in atTop, P (v i)) → ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
        Still hν v 𝒰 r :=
  still_free_of_record hν (exists_record_on hν hw hη.le) hw.quiet

/-- The marked time between local windows is calm in every large free box. -/
theorem still_free (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) : ∃ r : Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v →
      ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → Still hν v 𝒰 r := by
  obtain ⟨r,hr,hs⟩ := still_free_of_record (η := η) (P := Long.Profile.Selected ν η) hν
    (exists_record hν hF hW hη.le) (Long.Profile.Quiet.of_vanishing hν hF hW _)
  exact ⟨r,hr,fun v hj => hs v hj hj.selected⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
