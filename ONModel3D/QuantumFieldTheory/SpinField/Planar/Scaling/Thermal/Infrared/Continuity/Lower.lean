module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Realization
import Mathlib.Topology.Semicontinuity.Basic

/-! A low energy persisting in every neighborhood produces a shrinking
row with too large a doubling ratio. This rules out loss of the leading
energy even when the leading coefficients have no common lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {η W p b : ℝ} {H A : Dipole}
  {E : FieldLaw 2 → ℝ} {m : ℝ → ℝ → ℝ}

def Detects (P : FieldLaw 2) (G : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (H A : Dipole)
    (Q : FieldLaw 2) (e p : ℝ) : Prop :=
  ∀ (r S z : ℕ → ℝ), Tendsto S atTop atTop → HasFieldLimit atTop (zoom P G ∘ S) Q →
    Shrinks m p r S z → ∃ (φ : ℕ → ℕ) (a x : ℝ), StrictMono φ ∧
      Reads m (covariance P G H A) (r ∘ φ) (S ∘ φ) (z ∘ φ) e a x

theorem lower (ho : Reheat.Orbit P G η)
    (hs : ∀ Y ∈ cluster P G, ∃ Δ : ℝ, Scales Y Δ)
    (hr : ∀ Y ∈ cluster P G, ∀ Δ, Scales Y Δ →
      ∃ α > (0:ℝ), ∃ a > (0:ℝ), ∃ D, Radial Y H A Δ (E Y) α a 1 D)
    (hW : 0 < W) (hw : WallBound m W)
    (hc : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ covariance P G H A r s ∧ covariance P G H A r s ≤ W * m r s)
    (hproj : ∀ Y ∈ cluster P G, ∃ p ≥ E Y, Detects P G m H A Y (E Y) p) :
    LowerSemicontinuousOn E (cluster P G) := by
  intro Q hQ c hcl
  obtain ⟨b,hcb,hb⟩ := exists_between hcl
  obtain ⟨p,hp,hread⟩ := hproj Q hQ
  by_contra hbad
  have hfreq : ∃ᶠ Y in 𝓝[cluster P G] Q, E Y ≤ c := by
    intro hh
    apply hbad
    filter_upwards [hh] with Y hY
    exact lt_of_not_ge hY
  let F (r : ℝ) (k : ℕ) (z : ℝ) :=
    Selected m p r k z ∧
      (2:ℝ)^(-b) * covariance P G H A r (2^k*r) < covariance P G H A r (2*(2^k*r))
  have hf (U : Set (FieldLaw 2)) (hu : IsOpen U) (hq : Q ∈ U) (n : ℕ) :
      ∃ (r : ℝ) (k : ℕ) (z : ℝ), 1 ≤ r ∧ n ≤ k ∧ zoom P G (2^k*r) ∈ U ∧ F r k z := by
    have hu' : ∀ᶠ Y in 𝓝[cluster P G] Q, Y ∈ U :=
      mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hq)
    obtain ⟨Y,hYc,hY',hY⟩ := (hfreq.and_eventually
      (hu'.and (eventually_mem_set.mpr self_mem_nhdsWithin))).exists
    obtain ⟨Δ,hΔ⟩ := hs Y hY
    obtain ⟨α,hα,a,ha,D,h⟩ := hr Y hY Δ hΔ
    have hl := hYc.trans_lt hcb
    obtain ⟨r,k,z,hr',hk,hz,hi,hd⟩ := sample ho hY hΔ h hα ha
      (hl.trans (hb.trans_le hp)) hl hW hw (fun r h s h' => (hc r h s h').2)
      (hu.mem_nhds hY') n
    exact ⟨r,k,z,hr',hk,hi,hz,hd⟩
  obtain ⟨r,k,z,h₁,hk,hf',hz⟩ := realization (ho.extracts hs) hf
  obtain ⟨φ,a,x,_,ht⟩ := hread r _ z (large h₁ hk) hf'
    (shrinks h₁ hk (fun i => (hz i).1))
  refine hb.not_ge (test ht (fun i => (hz (φ i)).1.positive)
    (fun i => (hz (φ i)).1.doubled) ?_ (fun i => (hz (φ i)).2.le))
  intro i
  exact (hc _ (h₁ (φ i)) _ (le_mul_of_one_le_left (zero_le_one.trans (h₁ (φ i)))
    (one_le_pow₀ one_le_two))).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
