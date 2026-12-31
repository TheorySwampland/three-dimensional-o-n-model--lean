module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Buffer
public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Jump

/-! The finite cut estimate with a single deletion radius. The full score is
summed over the torus, but only sites near the frontier pay a variance increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {F : (Torus L b d → Spin N) → ℝ} {f : Torus L b d → ℝ}
open Stiffness.Predict (given continuous_given given_dependsOn)

structure Input (J : Torus L b d → Torus L b d → ℝ) (H : Torus L b d → SpinSpace N)
    (E : Axes N) (r D M P : ℝ) : Prop where
  control : Control J H D
  edges : Nearest J
  size : 0 ≤ M
  leak : ∀ U V, apart (r-1) U V → penalty J H E U V ≤ P

structure Probe (H : Torus L b d → SpinSpace N) (E : Axes N) (f : Torus L b d → ℝ)
    (B : Finset (Torus L b d)) (M : ℝ) : Prop where
  label : Label H E f
  support : ∀ i, i ∉ B → f i = 0
  bound : ∀ σ, |source E f σ| ≤ M

theorem Probe.depends (h : Probe H E f B M) :
    DependsOn (source E f) (B : Set (Torus L b d)) := by
  intro σ τ he
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · simp only [component,along,vectors,he i hi]
  · rw [h.support _ hi,zero_mul,zero_mul]

def toll (D M P : ℝ) := (2*D * (M * Real.exp D / Real.exp (-D))) * P

namespace Input

variable (h : Input J H E r D M P) (hf : Probe H E f B M)
    (hc : Continuous F) (hm : ∀ σ, |F σ| ≤ M) (hr : 1 ≤ r)

include h hf hc hm hr

theorem off (hd : DependsOn F (U : Set (Torus L b d))) (hi : ∀ j ∈ U, r < gap i j) :
    mean (spinAction J H) (fun σ => score J H E f i σ * F σ) ≤ toll D M P := by
  have hx : i ∉ U := fun hi' => by
    have h₀ := hi _ hi'
    rw [gap_self] at h₀
    exact h₀.not_ge (zero_le_one.trans hr)
  obtain ⟨h₁,h₂⟩ := blind_score J H E f i
  refine (mean_remote h.control i hc (continuous_score _ _ _ _ _) h₁ h₂
    (score_orthogonal J H E f i) hd hx hm (R := 2*D)
    (fun σ => (score_le h.control hf.label i σ).1.trans (score_le h.control hf.label i σ).2)).trans ?_
  have := h.control.positive
  have := h.size
  exact mul_le_mul_of_nonneg_left (h.leak _ _ (h.edges.off hi)) (by positivity)

variable (ha : DependsOn F (A : Set (Torus L b d))) (hs : apart t A S)
    (hs' : Side t B S) (hu : 0 < u) (ht : u+r+2 ≤ t) (hC : 0 ≤ C)
    (hv : ∀ j, (∀ k ∈ B, u ≤ gap j k) → mean (spinAction J H) (endpoint J H E.p f j) ≤ C)

include ha hs hs' hu ht hC hv

theorem point (i : Torus L b d) :
    mean (spinAction J H) (fun σ => score J H E f i σ * given J H S F σ) ≤
      toll D M P + if i ∈ strip r S then (2*D * Real.sqrt C) *
        Real.sqrt (variance J H F S - variance J H F (S \ disk r i)) else 0 := by
  by_cases hi : i ∈ strip r S
  · rw [ite_eq_left hi]
    have hu' (j) (hj : j ∈ starSet J i) (k) (hk : k ∈ B) : u ≤ gap j k :=
      le_trans (by linarith only [ht]) (hs'.near h.edges hi hj k hk)
    have hi' : i ∉ B := fun hi'' =>
      hu.not_ge ((hu' i (mem_star.mpr (.inl rfl)) i hi'').trans_eq (gap_self _))
    refine (prediction_step h.control hf.label hc (Finset.sdiff_subset (t := disk r i))
      i (hf.support _ hi') hC (fun j hj => hv j (hu' j hj))).trans (add_le_add_left ?_ _)
    exact h.off hf (continuous_given _ hc) (given_bound h.control.symm _ _ hc hm) hr
      (given_dependsOn _ _) fun _ hj => lt_of_not_ge fun he =>
        (Finset.mem_sdiff.mp hj).2 (mem_disk.mpr he)
  · rw [ite_eq_right hi,add_zero]
    exact h.off hf (continuous_given _ hc) (given_bound h.control.symm _ _ hc hm) hr
      (given_frontier h.control.symm ha (hs.disjoint (by linarith only [hr,ht,hu])))
      (h.edges.away hi)

theorem pair :
    mean (spinAction J H) (fun σ => given J H S F σ * source E f σ) ≤
      (Fintype.card (Torus L b d) : ℝ) * toll D M P +
        (2*D * Real.sqrt C) * Cylinder.Cuts.bill (variance J H F) r S + M*M*P := by
  refine (pair_le h.control.nonneg H E (continuous_given _ hc) (continuous_source _ _)
    (given_frontier h.control.symm ha (hs.disjoint (by linarith only [hr,ht,hu])))
    (given_bound h.control.symm _ _ hc hm) hf.depends hf.bound).trans ?_
  rw [mean_score h.control.symm hf.label.same _ (continuous_given _ hc)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (h.leak _ _ ((hs'.frontier h.edges).weaken (by linarith only [ht,hu]))) (mul_self_nonneg _))
  refine (Finset.sum_le_sum fun i _ => h.point hf hc hm hr ha hs hs' hu ht hC hv i).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum]
  rfl

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
