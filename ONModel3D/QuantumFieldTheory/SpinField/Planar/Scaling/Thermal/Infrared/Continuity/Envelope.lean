module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Lower

/-! Control the starting history on a single heated realization by
normalizing an escaping wall record. This uses only the single-law
shrinking test and dispenses with a reflected comparison at fixed scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open Mode (power)

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole}
  {m : ℝ → ℝ → ℝ} {S : ℕ → ℝ} {η Δ e α a D W p : ℝ}

theorem Detects.weaken (h : Detects P G m H A Q e p) {q : ℝ} (hq : q ≤ p) :
    Detects P G m H A Q e q := by
  intro r s z hs hf hm
  refine h r s z hs hf ⟨hm.inner,hm.support,hm.positive,fun l b hb => hm.walls l b ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hq).trans_lt hb

theorem envelope (ho : Reheat.Orbit P G η) (hx : Extracts P G)
    (hS : Tendsto S atTop atTop) (hf : HasFieldLimit atTop (zoom P G ∘ S) Q)
    (hΔ : Scales Q Δ) (h : Radial Q H A Δ e α a 1 D) (hα : 0 < α)
    (hw : WallBound m W) (hp : e ≤ p) (hd : Detects P G m H A Q e p) :
    ∃ B > (0:ℝ), ∀ j : ℕ, ((2:ℝ)^j)^e * level m S j ≤ B := by
  by_contra! hn
  have hu : Unbounded m e S := hn
  let F (r : ℝ) (k : ℕ) (z : ℝ) :=
    Selected m e r k z ∧ (∀ j ≤ k, peak m e S j < value m e r (k+1)) ∧
      |power e k * covariance P G H A r (2^k*r)| ≤ |a| + 1
  obtain ⟨l,hl⟩ := eventually_atTop.mp
    ((Mode.leading h hα).abs.eventually_lt_const (lt_add_one _))
  have hv (U : Set (FieldLaw 2)) (hU : IsOpen U) (hq : Q ∈ U) (n : ℕ) :
      ∃ (r : ℝ) (k : ℕ) (z : ℝ), 1 ≤ r ∧ n ≤ k ∧ zoom P G (2^k*r) ∈ U ∧ F r k z := by
    obtain ⟨k,hk,B,hB,hin,hout⟩ := record hu (max n l)
    have hk' := max_le_iff.mp hk
    have ht : Tendsto (fun i => zoom P G (2^k*S i)) atTop (𝓝 Q) := by
      have hk₀ : 0 < (2:ℝ)^k := by positivity
      apply zoom_limit_fixed ho.strict.positive hS hf.1 hΔ hk₀
      rw [← ho.power (show Q ∈ cluster P G from ⟨S,hS,hf.1⟩) hΔ _ hk₀]
      exact ho.ratio_at_limit hS hf.1 hk₀
    have hc := Mode.covariance_limit ho hS hf hΔ H A 0 k
    simp only [Mode.radius, pow_zero, inv_one, one_mul] at hc
    obtain ⟨i,⟨⟨z,hz⟩,hw'⟩,hi,hU',hc'⟩ := ((retain hw hS hB hin hout).and_eventually
      ((hS.eventually_ge_atTop 1).and ((ht.eventually (hU.mem_nhds hq)).and
        ((hc.const_mul _).abs.eventually_le_const (hl k hk'.2))))).exists
    exact ⟨S i,k,z,hi,hk'.1,hU',hz,hw',hc'⟩
  obtain ⟨r,k,z,h₁,hk,hf',hz⟩ := realization hx hv
  obtain ⟨φ,a',x,hφ,hr⟩ := hd.weaken hp r _ z (large h₁ hk) hf'
    (shrinks h₁ hk (fun i => (hz i).1))
  exact obstruction (r := r ∘ φ) (k := k ∘ φ) (z := z ∘ φ)
    (fun i => (hz (φ i)).1)
    ((hu.diverge hk (r := r) (fun i => (hz i).2.1)).comp hφ.tendsto_atTop)
    (fun i => (hz (φ i)).2.2) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
