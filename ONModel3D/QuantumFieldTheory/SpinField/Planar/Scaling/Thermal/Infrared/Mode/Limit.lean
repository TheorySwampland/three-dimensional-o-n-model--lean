module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Trial
public import Mathlib.Order.Filter.Curry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Iterated

/-! Take the mesh limit, the scale limit and then the dyadic depth limit
in that order. The reference dipole may be at any fixed dyadic fraction
of the scale, even one depending on the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Critical.Interaction Filter
open StatisticalMechanics.PhaseDiagram.Quenched (tendsto_iterated)
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {L : ℕ → Row} {H A : Dipole}
  {S : ℕ → ℝ} {η Δ e α a D : ℝ}

/-- Three successive indices, depth, macroscopic radius and fine mesh. -/
abbrev Stage := ℕ × ℕ × ℕ

def stages : Filter Stage := atTop.curry (atTop.curry atTop)

theorem stages_iff {f : Stage → Prop} :
    (∀ᶠ p in stages, f p) ↔ ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ᶠ n in atTop, f (k,i,n) := by
  simp only [stages, eventually_curry_iff]

theorem leading (h : Radial Q H A Δ e α a 1 D) (hα : 0 < α) :
    Tendsto (fun k => power e k * covariance Q (fun t => t^(-2*Δ)) H A 1 (2^k))
      atTop (𝓝 a) := by
  have ht := ((tendsto_rpow_neg_atTop (show 0 < 4*α by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))).mul_const D
  rw [zero_mul] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ht)
  intro k
  rw [Real.dist_eq]
  simpa only [mul_one] using! h.error k

theorem covariance_limit (ho : Reheat.Orbit P G η) (hS : Tendsto S atTop atTop)
    (hq : HasFieldLimit atTop (zoom P G ∘ S) Q) (hΔ : Scales Q Δ)
    (H A : Dipole) (j m : ℕ) :
    Tendsto (fun i => covariance P G H A (radius j (S i)) (2^m*radius j (S i))) atTop
      (𝓝 (covariance Q (fun t => t^(-2*Δ)) H A 1 (2^m))) := by
  let t := ((2:ℝ)^j)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hm : (0:ℝ) < 2^m := by positivity
  have hQ : Q ∈ cluster P G := ⟨S,hS,hq.1⟩
  have hh (u) (hu : 0 < u) : Tendsto (fun i => G (u*S i) / G (S i)) atTop
      (𝓝 (u^(-2*Δ))) := by
    rw [← ho.power hQ hΔ u hu]
    exact ho.ratio_at_limit hS hq.1 hu
  have he := covariance_zoom (G := fun u => u^(-2*Δ)) Q H A ht
    (Real.rpow_pos_of_pos ht _) zero_lt_one hm
  rw [zoom_fixed hΔ ht, one_mul] at he
  have hf : covariance Q (fun s => s^(-2*Δ)) H A 1 (2^m) =
      covariance Q (fun s => s^(-2*Δ)) H A t (2^m*t) := by
    refine Eq.trans ?_ he
    simp only [covariance, one_mul, Real.one_rpow, Real.mul_rpow hm.le ht.le, div_self (Real.rpow_pos_of_pos ht _).ne',
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht _).ne']
  rw [hf]
  refine (tendsto_covariance_of_tendsto hq (g := fun i u => G (u*S i) / G (S i))
    (G := fun u => u^(-2*Δ)) H A (hh t ht) (hh _ (mul_pos hm ht))
    (by positivity) (by positivity)).congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0] with i hi
  simpa only [radius,t, Function.comp_apply, mul_assoc] using!
    covariance_zoom P H A hi (ho.strict.positive _ hi) ht (mul_pos hm ht)

def sample (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole) (S : ℕ → ℝ)
    (e : ℝ) (j : ℕ) (m : ℕ → ℕ) (p : Stage) : ℝ :=
  let x := radius (j+p.1) (S p.2.1)
  power e (m p.1) * covariance (L p.2.2).field G H A x (2^(m p.1)*x)

theorem sample_limit (ho : Reheat.Orbit P G η) (hS : Tendsto S atTop atTop)
    (hq : HasFieldLimit atTop (zoom P G ∘ S) Q) (hΔ : Scales Q Δ)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P) (h : Radial Q H A Δ e α a 1 D)
    (hα : 0 < α) (j : ℕ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (sample L G H A S e j m) stages (𝓝 a) := by
  refine tendsto_iterated (f := fun k p => sample L G H A S e j m (k,p)) ?_
    ((leading h hα).comp hm)
  intro k
  let x := fun i => radius (j+k) (S i)
  exact tendsto_iterated (f := fun i n => sample L G H A S e j m (k,i,n))
    (fun i => (tendsto_covariance hl G H A (x i) (2^(m k)*x i)).const_mul _)
    ((covariance_limit ho hS hq hΔ H A (j+k) (m k)).const_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
