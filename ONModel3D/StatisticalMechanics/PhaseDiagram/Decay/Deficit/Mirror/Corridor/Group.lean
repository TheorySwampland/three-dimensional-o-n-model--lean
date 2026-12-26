module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor.Order

/-! The moving endpoints use one strip. The remaining endpoints also use the half-space bounded by the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor

open Finset

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Cumulant.Model (IsFace)
open Merge (Strip Region Offset shares)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n : Normal} {x : κ → Site} {r : ℕ} {f : κ → ι → Fin 3}

open Mirror.Insert (Rule)
open Sheet (Motion)
open Signed (Track)
open Touch (Choice)

variable {α : Type} [DecidableEq ι] [DecidableEq α]
  {R : Rule ι α} {M : Motion R} {hit : ι → Finset κ} {T : Track κ (Choice R)}
  {L U : ι → ℤ} {i : ι} {j k : κ}

variable {p : ℤ} {m W : ℝ}

def positive (p : ℤ) (x : κ → Site) :=
  univ.filter fun k => p ≤ x k 0

def front (T : Track κ (Choice R)) (p : ℤ) :=
  positive p (T.x T.origin) ∪ T.H

def groups (T : Track κ (Choice R)) (hit : ι → Finset κ) (n : Normal) (L : ι → ℤ)
    (p : ℤ) (z : Choice R) (k : κ) : List (Finset κ) :=
  band (code T hit n L) k ::
    if k ∈ T.H then [] else Price.sides (positive p (T.x z)) k

omit [DecidableEq κ] in
theorem mem_positive : k ∈ positive p x ↔ p ≤ x k 0 := by simp [positive]

omit [DecidableEq κ] in
theorem plane (h : ∀ k, p + r ≤ x k 0 ∨ x k 0 ≤ p - r) :
    Price.Plane p r x (positive p x) := by
  constructor
  · intro k hk
    rw [mem_positive] at hk
    have := h k
    omega
  · intro k hk
    rw [mem_positive] at hk
    have := h k
    omega

theorem Route.region (h : Route M hit T n L U ⌊W/m⌋₊)
    (hp : ∀ z k, p + ⌊W/m⌋₊ ≤ T.x z k 0 ∨ T.x z k 0 ≤ p - ⌊W/m⌋₊)
    (z : Choice R) : Region m W (T.x z) (groups T hit n L p z) := by
  have hs := (plane (hp z)).region (L := W) (M := m) le_rfl
  constructor
  · intro k
    by_cases hk : k ∈ T.H <;> simp [groups,hk,Price.sides]
  · intro k B hB
    rw [groups,List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact mem_band.2 rfl
    split at hB
    · contradiction
    · exact hs.center k B hB
  · intro k B hB
    rw [groups,List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact (h.ordered z).strip h.face _
    split at hB
    · contradiction
    · exact hs.gap k B hB

theorem Route.shares_iff (h : Route M hit T n L U r) (z : Choice R) :
    shares (groups T hit n L p z) k j ↔
      code T hit n L j = code T hit n L k ∧ (k ∈ front T p ↔ j ∈ front T p) := by
  have he : shares (groups T hit n L p z) k j ↔
      code T hit n L j = code T hit n L k ∧
        (k ∉ T.H → (k ∈ positive p (T.x z) ↔ j ∈ positive p (T.x z))) := by
    by_cases hk : k ∈ T.H
    · simp [shares,groups,hk,mem_band]
    · rw [shares, groups, ite_eq_right hk, imp_iff_right hk, ← Price.shares_iff]
      simp only [shares, List.mem_cons, or_imp, forall_and, forall_eq, mem_band]
  rw [he]
  refine and_congr_right fun hcode => ?_
  have ht := (h.common hcode).1
  by_cases hk : k ∈ T.H
  · simp [front, hk, ht.2 hk]
  · have hj := mt ht.1 hk
    simp [front, hk, hj, mem_positive, h.fixed z k hk, h.fixed z j hj]

def key (T : Track κ (Choice R)) (hit : ι → Finset κ) (n : Normal) (L : ι → ℤ)
    (p : ℤ) (k : κ) : ℤ :=
  number (code T hit n L k,decide (k ∈ front T p))

theorem Route.key_eq (h : Route M hit T n L U r) (z : Choice R) (k j : κ) :
    shares (groups T hit n L p z) k j ↔ key T hit n L p k = key T hit n L p j := by
  rw [h.shares_iff, key, key, number_inj.eq_iff, Prod.mk.injEq]
  simp [eq_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor
end
