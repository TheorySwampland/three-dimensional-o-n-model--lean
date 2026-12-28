module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Reveal

/-! Covariance on a periodic graph in terms of the overlap of two independent signs at fixed radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

variable {D F ω o : Edge T → Bool}

open Stiffness.Frozen (union prob prob_mono spot Allowed graph_le)
variable [Fintype T] [DecidableEq T]

open Stiffness.Frozen (extra extra_mem success success_le signAt)
variable {a g : T → ℝ}

def cov (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (x y : T) :=
  (wire p).mean (strength β p a g) (fun b => signAt b (some x) * signAt b (some y)) -
    (wire p).mean (strength β p a g) (fun b => signAt b (some x)) *
    (wire p).mean (strength β p a g) (fun b => signAt b (some y))

def overlap (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (x : T) (U : Finset Site) :=
  (wire p).mismatch (strength β p a g) (U.image (place x p)) (fun z => a z ^ 2)

def sumOverlap (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (x : T)
    (r k : ℕ) (A : Finset (Finset Site)) :=
  ∑ C ∈ A, ∑ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card),
    2 * overlap β p a g x (cells r S)

theorem cov_nonneg (hβ : 0 ≤ β) (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i)
    (p : Site →+ T) (x y : T) : 0 ≤ cov β p a g x y := by
  rw [cov, ← Wiring.openMass_apart]
  exact Wiring.openMass_nonneg (strength_nonneg hβ p ha hg) x y _

theorem Family.cov_le (hf : Family r R k A)
    (hi : Set.InjOn p (box (3*R) : Set Site)) (hy : Far x y p R)
    (hβ : 0 ≤ β) (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i)
    (hd : 0 ≤ δ)
    (hopen : ∀ C ∈ A, ∀ B ⊆ C, k ≤ 2*B.card →
      ∃ c ∈ B, ∀ z ∈ move c (box r), δ ≤ a (place x p z)) :
    cov β p a g x y ≤ (1 - success (β * (δ*δ)) r)^(k/4) +
      sumOverlap β p a g x r k A := by
  have hs := strength_nonneg hβ p ha hg
  have hq : success (β * (δ*δ)) r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (sq_nonneg _) _, success_le _ _⟩
  rw [cov, ← Wiring.openMass_apart]
  have hsub : {o | some x ∉ (wire p).component o} ⊆
      {o | some x ∉ (wire p).component o ∧ o ∉ Avoided x p r k A} ∪ Avoided x p r k A := by
    intro o ho
    by_cases h : o ∈ Avoided x p r k A
    · exact .inr h
    exact .inl ⟨ho,h⟩
  refine (Wiring.openMass_mono hs _ _ hsub).trans ((Wiring.openMass_union_le hs _ _ _ _).trans
    (add_le_add ?_ ?_))
  · refine Wiring.openMass_le hs _ (pow_nonneg (sub_nonneg.mpr hq.2) _) fun D hD F => ?_
    have hh := hf.reveal hi hy (extra_mem (strength β p a g)) hq (fun C hC B hB hk => by
      obtain ⟨c,hc,h⟩ := hopen C hC B hB hk
      exact ⟨c,hc,product hβ hd h⟩) hD F
    convert hh
  · have he : Avoided x p r k A = ⋃ C ∈ A, ⋃ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card),
        {o | ∀ z ∈ cells r S, some (place x p z) ∉ (wire p).component o} := by
      ext o
      simp only [Avoided, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_powerset, exists_prop, and_assoc]
    rw [he]
    refine (Wiring.openMass_biUnion_le hs _ _ _ _).trans (Finset.sum_le_sum fun C _ =>
      (Wiring.openMass_biUnion_le hs _ _ _ _).trans (Finset.sum_le_sum fun S _ => ?_))
    refine le_trans (Wiring.openMass_mono hs _ _ ?_)
      (Wiring.openMass_avoid hs x y ((cells r S).image (place x p)) (fun z => a z ^ 2))
    intro o ho z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact ho w hw

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
