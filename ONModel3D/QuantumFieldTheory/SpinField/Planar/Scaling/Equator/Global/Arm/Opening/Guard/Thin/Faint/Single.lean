module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One piece of a thin planar set

A planar set that approaches a segment inside one cube becomes independent
of all spins that stay outside a larger cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Recovery Recovery.Block
open Recovery.Block.Unit (Rectangular distance)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p q : Point 2}

/-- The part of a set of sites in the balls around the midpoints. -/
@[expose] noncomputable def core (p q : Point 2) (N : ℕ) (R : ℝ) (a : Spacing) (P : Finset Site) : Finset Site :=
  P.filter fun x => ∃ i < N, location a x ∈ Metric.ball (middle p q N i) R

theorem gaps (hc : Corner ν) (hpq : p ≠ q) {N : ℕ} (hN : 0 < N) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) : ∃ R τ : ℝ, 0 < R ∧ R < ‖q - p‖/(2*N) ∧ 0 < τ ∧ ∀ᶠ r : ℝ in atTop,
      ∀ (a : Spacing) (P Q : Finset Site), a.val = r⁻¹ → Flat P →
        (∀ x ∈ P, ∃ c ∈ segment ℝ p q, dist (location a x) c ≤ τ) →
        (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) →
          Layer.cmi ν ∅ P Q ≤ Layer.cmi ν ∅ (core p q N R a P) Q + ε := by
  obtain ⟨g,hg,ht⟩ := trim hc (N+1) hs hε
  obtain ⟨R,τ,hR,hR',hτ,hh⟩ := cover hpq hN (half_pos hg)
  refine ⟨R,τ,hR,hR',hτ,?_⟩
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with r hr h₀ a P Q ha hP hn hd
  have hex (x : Site) : ∃ i : Fin (N+1), x ∈ P \ core p q N R a P →
      dist (location a x) (divide p q N i.val) ≤ g/2 := by
    by_cases hx : x ∈ P \ core p q N R a P
    · obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
      rcases hh _ (hn x hx) with h|⟨i,hi,h⟩
      · exact (hx' (Finset.mem_filter.mpr ⟨hx,h⟩)).elim
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,fun _ => h⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose κ hκ using hex
  refine hr κ P _ Q hP (Finset.filter_subset _ _) (fun x hx y hy he => ?_) hd
  have h₁ := hκ x hx
  have h₂ := hκ y hy
  rw [← he] at h₂
  have h₃ := dist_triangle_right (location a x) (location a y) (divide p q N (κ x).val)
  rw [distance,ha,inv_mul_eq_div] at h₃
  exact (div_le_iff₀ h₀).mp (by linarith only [h₁,h₂,h₃])

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {E : Set (Point 2)}

theorem single (hν : IsFreeBoundaryState betaChi ν) (hg : Germ ν) (hdec : Decouples ν)
    (hc : Corner ν) (hS : IsRawField S) (ha : Vanishing a)
    (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hpq : p ≠ q)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (har : ∀ n, (a n).val = (r n)⁻¹)
    {o : Point 2} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hE : Disjoint (closure (Metric.ball o R₀)) (closure E))
    {P Q : ℕ → Finset Site} (hP : ∀ n, Flat (P n))
    (hPD : ∀ n, (P n : Set Site) ⊆ location (a n) ⁻¹' Metric.ball o R₀)
    (hPn : ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop, ∀ x ∈ P n,
      ∃ c ∈ segment ℝ p q, dist (location (a n) x) c ≤ τ)
    (hQ : ∀ n, (Q n : Set Site) ⊆ location (a n) ⁻¹' E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Layer.cmi ν ∅ (P n) (Q n) ≤ ε := by
  have hD : Rectangular (Metric.ball o R₀) := Separation.Transfer.rectangular o hR₀
  obtain ⟨d,hd,hgap⟩ := hD.separated hE
  let K := ‖o‖ + R₀
  obtain ⟨δ,hδ,hdec⟩ := hdec K d (ε/2) hd (half_pos hε)
  obtain ⟨w,hw,hrem⟩ := remote hν hg hS ha h hμ hD hE p q hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (‖q - p‖/w)
  have hN' : (0:ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hw.le) hN
  have hN₀ : 0 < N := by exact_mod_cast hN'
  obtain ⟨R,τ,hR,hR',hτ,hgaps⟩ := gaps hc hpq hN₀ hd (half_pos hε)
  have hRw : R < w := by
    refine hR'.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hw).mp hN
    have h₀ : 0 < (N:ℝ)*w := by positivity
    linarith only [this,h₀]
  let C (i : Fin N) := Metric.ball (middle p q N i.val) R
  have hweak := hrem (Fin N) C (fun i => Separation.Transfer.rectangular _ hR)
    (fun i k hik => separated hN₀ hR' fun he => hik (Fin.ext he))
    (Set.iUnion_subset fun i x hx => Metric.mem_thickening_iff.mpr
      ⟨_,middle_mem i.isLt,(Metric.mem_ball.mp hx).trans hRw⟩)
  filter_upwards [hweak,hr.eventually hdec,hr.eventually hgaps,hPn τ hτ,
    hr.eventually_gt_atTop 0] with n hn₁ hn₂ hn₃ hn₄ h₀
  have hsub : core p q N R (a n) (P n) ⊆ P n := Finset.filter_subset _ _
  have hdist : ∀ x ∈ P n, ∀ y ∈ Q n, d*r n ≤ ‖x - y‖ := fun x hx y hy => by
    have h₁ := hgap _ (hPD n hx) _ (hQ n hy)
    rw [distance,har,inv_mul_eq_div] at h₁
    exact (le_div_iff₀ h₀).mp h₁
  have hnorm : ∀ x ∈ P n, ‖x‖ ≤ K*r n := fun x hx => by
    have h₁ := Metric.mem_ball.mp (hPD n hx)
    have h₂ : location (a n) 0 = 0 := by funext i; simp [location]
    have h₃ := distance (a n) x 0
    rw [h₂,sub_zero,dist_zero_right,har,inv_mul_eq_div] at h₃
    have h₄ := norm_le_norm_add_norm_sub' (location (a n) x) o
    rw [← dist_eq_norm] at h₄
    refine (div_le_iff₀ h₀).mp ?_
    rw [← h₃]
    unfold K
    linarith only [h₁,h₄]
  have hw₁ : Weak ν (core p q N R (a n) (P n)) (Q n) δ := by
    refine hn₁ _ _ (fun x hx => hPD n (hsub hx)) (fun x hx => ?_) (hQ n)
    obtain ⟨_,i,hi,hx⟩ := Finset.mem_filter.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  have h₁ := hn₂ _ _ (fun x hx => hnorm x (hsub hx)) (fun x hx => hdist x (hsub hx)) hw₁
  have h₂ := hn₃ (a n) (P n) (Q n) (har n) (hP n) hn₄ hdist
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint
