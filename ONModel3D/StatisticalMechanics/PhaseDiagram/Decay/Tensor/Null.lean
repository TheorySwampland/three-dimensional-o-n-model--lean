module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Cross
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Partition

/-! The normalized three-point function of one double and two ordinary labels
is harmonic in each ordinary label away from the double one, in the weak form
used in tensor/apply.md: it is negligible on the Laplacian of every test
function supported away from the origin. No limit kernel is extracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open Growth (table triple Profile)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → ℕ} {φ : Space → ℝ} {a ρ C₀ : ℝ}

/-- The hypotheses on a sequence of radii: they are qualified for the second
charge and the ordinary field is asymptotically Gaussian with the Newton kernel. -/
structure IsFlat (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ C₀ : ℝ)
    (R : ℕ → ℕ) : Prop where
  tendsto : Tendsto R atTop atTop
  record : ∀ n, IsRecord (double i j ν) ρ C₀ (R n)
  newton : IsNewtonian i j ν R
  wick : IsWick i j ν R

private theorem side_small (h : Threshold.BoundaryState β ν) (p : Profile i j ν)
    (hS : Separated i j ν ρ C₀) (hρ : 0 ≤ ρ) (hF : IsFlat i j ν ρ C₀ R)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {L : ℕ} (hL : 1 ≤ L)
    (hs : tsupport φ ⊆ Metric.ball 0 L) {k : Fin 3} {e : ℤ} {c : ℝ} (he : e = 1 ∨ e = -1)
    (hk : ∀ x ∈ tsupport φ, c ≤ e * x k) (hc0 : 0 < c) (hc1 : c ≤ 1) (ha0 : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ x, g x ≠ 0 → x ∈ box (L * R n) ∧ a * R n ≤ radius x) →
      |∑ q ∈ box (3 * L * R n) ×ˢ box (3 * L * R n), laplacian φ (point (R n) q.1) * g q.2 *
        triple i j ν 0 q.1 q.2| ≤ ε * ((R n)^6 * double i j ν (R n) * axial i j ν (R n)) := by
  filter_upwards [near_small h p hρ hF.tendsto hF.record hF.newton hF.wick hφ hc hL hs he hk hc0
      hc1 (half_pos hε),
    far_small h p hS hF.tendsto hF.record hF.newton hφ hc hL hs he hk hc0 hc1 ha0 (half_pos hε)]
    with n h1 h2 g hg hgs
  set T : ℤ := (⌊c * R n⌋₊ : ℤ)
  let g₁ : Site → ℝ := fun x => if T ≤ 4 * (e * x k) then g x else 0
  let g₂ : Site → ℝ := fun x => if T ≤ 4 * (e * x k) then 0 else g x
  have hsum (x : Site) : g x = g₁ x + g₂ x := by
    simp only [g₁,g₂]
    split_ifs <;> simp
  have h3 := h1 g₁ (fun x => by
    simp only [g₁]
    split_ifs
    · exact hg x
    · simp) (fun x hx => by
    simp only [g₁] at hx
    split_ifs at hx with h0
    · exact ⟨(hgs x hx).1,h0⟩
    · exact absurd rfl hx)
  have h4 := h2 g₂ (fun x => by
    simp only [g₂]
    split_ifs
    · simp
    · exact hg x) (fun x hx => by
    simp only [g₂] at hx
    split_ifs at hx with h0
    · exact absurd rfl hx
    · exact ⟨(hgs x hx).1,not_le.mp h0,(hgs x hx).2⟩)
  have h5 := (abs_add_le _ _).trans (add_le_add h3 h4)
  rw [← Finset.sum_add_distrib] at h5
  refine (le_of_eq ?_).trans (h5.trans_eq (by ring))
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hsum q.2]
  ring

theorem triple_null (h : Threshold.BoundaryState β ν) (p : Profile i j ν)
    (hS : Separated i j ν ρ C₀) (hρ : 0 ≤ ρ) (hF : IsFlat i j ν ρ C₀ R)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (h0 : (0 : Space) ∉ tsupport φ)
    {L : ℕ} (hL : 1 ≤ L) (hs : tsupport φ ⊆ Metric.ball 0 L) (ha0 : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ x, g x ≠ 0 → x ∈ box (L * R n) ∧ a * R n ≤ radius x) →
      |∑ q ∈ box (3 * L * R n) ×ˢ box (3 * L * R n), laplacian φ (point (R n) q.1) * g q.2 *
        triple i j ν 0 q.1 q.2| ≤ ε * ((R n)^6 * double i j ν (R n) * axial i j ν (R n)) := by
  obtain ⟨c,ψ,hc0,hψ,hsum⟩ := exists_split hφ hc h0
  have hp (t : Fin 3 × Bool) := side_small (k := t.1) (e := if t.2 then 1 else -1)
    (c := min c 1) h p hS hρ hF (hψ t).1 (hψ t).2.1 hL ((hψ t).2.2.1.trans hs)
    (by split <;> simp) (fun x hx => (min_le_left _ _).trans (((hψ t).2.2.2 x hx).trans_eq (by
      split <;> simp))) (by positivity) (min_le_right _ _) ha0 (by positivity : 0 < ε / 6)
  filter_upwards [eventually_all.mpr hp] with n hn g hg hgs
  have he : (∑ q ∈ box (3 * L * R n) ×ˢ box (3 * L * R n), laplacian φ (point (R n) q.1) * g q.2 *
      triple i j ν 0 q.1 q.2) = ∑ t, ∑ q ∈ box (3 * L * R n) ×ˢ box (3 * L * R n),
        laplacian (ψ t) (point (R n) q.1) * g q.2 * triple i j ν 0 q.1 q.2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hsum,Finset.sum_mul,Finset.sum_mul]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun t _ => hn t g hg hgs).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
