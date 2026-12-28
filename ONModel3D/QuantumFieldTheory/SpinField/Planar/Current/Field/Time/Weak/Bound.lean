module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A uniform weak-field clock estimate. A single superlinear history
supplies the charge history for both local tests, at the same radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical (slidingConstant)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (ghost level)
open Twist.Row
open Twist.Row.Jump (tile)
open scoped ENNReal

/-- The constants precede both radii and every choice of the field.
The starting vertex is arbitrary, including vertices inside the band. -/
abbrev Bound (η C₀ : ℝ) (B : ℕ) : Prop :=
  ∃ D K₀ : ℝ, 0 < D ∧ 1 ≤ K₀ ∧ ∀ s j : ℕ,
    let t : ℕ := 2^j
    let K : ℝ := (s:ℝ)/t
    K₀ ≤ K → NonGaussian.Charge.Regular (X betaChi) (1+η) C₀ t →
    ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (S : Finset (Cube P)), Disjoint S (ball (4*s) o) →
      ∀ q, Fresh (ball (4*s) o) q → ∀ (y : Cube P) (h : ℝ) (hh : 0 ≤ h) (u : ℝ),
      0 < u → u ≤ 1 → ∀ f : ℝ, 0 < f → f ≤ level betaChi s * Real.sqrt u →
      let W := ghost (Region.graph P) S hh
      let Q := Source.table q u
      let p := Region.place o
      (∀ i ∈ ball (3*s) o, NonGaussian.Bridge.response W Q (some i) none ≤ f) →
      ∃ E ⊆ region s t, (E.card:ℝ) ≤ D*(s:ℝ)^3/K^B ∧
        window W Q (some y) none (some ∘ p) (region s t \ E) ≤
          ENNReal.ofReal (D*K^(B+2)*f*Jump.mean (Region.graph P) q p (box (3*s)) y /
            density s * unit t)

theorem bound_of (hex : ExchangeAt)
    (ha : ∀ {ρ F : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F → AverageAt ρ F)
    {η C₀ : ℝ} (hη : 0 < η) (hη' : η < 1/2) (hC : 1 ≤ C₀) (B : ℕ) :
    Bound η C₀ B := by
  let ρ := 3-η/2
  have hρ : 2 ≤ ρ := by unfold ρ; linarith
  have hρ' : ρ < 3 := by unfold ρ; linarith
  have hρ₀ : 0 ≤ ρ := zero_le_two.trans hρ
  obtain ⟨F,hF,hist⟩ := history free_at_chi (show 1 < 1+η by linarith)
    (zero_lt_one.trans_le hC) hρ₀ hρ' (by unfold ρ; linarith)
  obtain ⟨e,H,he,hH,L₁,hL₁,ho⟩ := ordinary hρ₀ hρ' hF
  obtain ⟨ε,A,hε,hA,L₂,_,hav⟩ := ha hρ hρ' hF
  let D := max (686*A) (686*8*(H+343)/(e/2)*slidingConstant)
  let K₀ := max (max (L₁:ℝ) (L₂:ℝ)) (max (ε⁻¹^2*slidingConstant) (2*slidingConstant/e))
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < 686*A) (le_max_left ..)
  have hK₀ : 1 ≤ K₀ :=
    le_trans (show 1 ≤ (L₁:ℝ) by exact_mod_cast (show 1 ≤ L₁ by omega))
      ((le_max_left ..).trans (le_max_left ..))
  refine ⟨D,K₀,hD,hK₀,?_⟩
  intro s j t K hK hreg
  have ht : 1 ≤ t := one_le_pow₀ one_le_two
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hK
  have hs₁ : L₁*t ≤ s := by exact_mod_cast (le_div_iff₀ ht').mp (max_le_iff.mp h₁).1
  have hs₂ : L₂*t ≤ s := by exact_mod_cast (le_div_iff₀ ht').mp (max_le_iff.mp h₁).2
  have hs : 7*t ≤ s := (Nat.mul_le_mul_right t (by omega : 7 ≤ L₁)).trans hs₁
  have hr := hist t ht hreg
  filter_upwards [ho t ht hr,hav j hr,
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(4*s)))]
    with P hO hV hp o S hS q hq y h hh u hu hu' f hf hf' W Q p hcap
  have hQ := Source.table_nonneg hq.1 hu.le
  obtain ⟨hsmall,hcost⟩ := scale_cap ht (by omega : t ≤ s) hε he
    (max_le_iff.mp h₂).1 (max_le_iff.mp h₂).2 hu hf hf'
  refine combine (Region.graph P) q W hQ (table_le hq.2.1 hu') p y ht hs he hH.le hf.le hA.le
    (le_max_left ..) (le_max_right ..) B ?_
  intro z hz
  have hsub₁ := centered (o := o) hp hs hs₁ hz
  have hsub₂ := centered (o := o) hp hs hs₂ hz
  have hq₁ : Fresh (ball (L₁*t) (p z)) q :=
    ⟨hq.1,hq.2.1,fun i hi => hq.2.2 i (hsub₁ hi)⟩
  have hq₂ : Fresh (ball (L₂*t) (p z)) q :=
    ⟨hq.1,hq.2.1,fun i hi => hq.2.2 i (hsub₂ hi)⟩
  have hlocal (i) (hi : i ∈ tile t z) :
      NonGaussian.Bridge.response W Q (some (p i)) none ≤ f :=
    hcap _ (Region.place_mem (by omega : 2*(3*s) < P.val) o (inside hs hz hi))
  exact local_bound hex (hO o z q hq₁) hq.1 hq.2.1 he hh ht hH.le hu hu' hf
    (one_le_pow₀ (hK₀.trans hK)) hcost y hlocal
    (hV o z S q h hh u hu hu' f hf hq₂ (hS.mono_right hsub₂) hsmall hlocal)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
