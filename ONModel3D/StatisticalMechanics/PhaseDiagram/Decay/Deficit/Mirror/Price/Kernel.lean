module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Plane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Dyadic

/-! The estimate for one wide or two-sided cumulant, in terms of the prices at the original
positions of the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open MeasureTheory
open Merge (Levels Wide Offset)
open Cumulant.Count (kernel kernel_eq Narrow fullPrice)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι → Site} {A : Finset ι}
  {L M : ℝ} {J : ℕ}

theorem wide_single (h : Offset (3*L) x y (sides A)) (hL : 1 ≤ L) (hj : Levels M L J)
    (hwide : ¬ (Narrow L x ∧ (A = ∅ ∨ A = univ))) :
    Wide M J y {(univ : Finset ι).map .some} := by
  intro _ C hC
  rw [mem_singleton.1 hC]
  have hm (i : ι) : some i ∈ (univ : Finset ι).map .some := mem_map.2 ⟨i, mem_univ _,rfl⟩
  by_contra! he
  have hd (i j : ι) (c : Fin 3) : |(y i c:ℝ) - y j c| ≤ L :=
    (he i j c (hm i) (hm j)).trans hj.low
  have same (i j : ι) : Merge.shares (sides A) i j := by
    by_contra hs
    have h₁ := h.far i j hs (.axis 0) (.inl ⟨0,rfl⟩)
    change 3 * L ≤ |((2 * y i 0 - 2 * y j 0 : ℤ):ℝ)| at h₁
    rw [← mul_sub, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, abs_mul, abs_two] at h₁
    linarith [hd i j 0]
  refine hwide ⟨fun i j c => ?_,?_⟩
  · have he : x i c - x j c = y i c - y j c := congrFun (h.same i j (same i j)) c
    rw [← Int.cast_sub, he, Int.cast_sub]
    linarith [hd i j c]
  · rcases A.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · exact .inl he
    · exact .inr (eq_univ_of_forall fun j => (shares_iff i j |>.1 (same i j)).1 hi)

variable {N : ℕ+} {a b : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β ρ : ℝ}

theorem kernel_plane (h : Setting β ν a b) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double a b ν) ρ C₀ R →
      ∀ L : ℝ, 1 ≤ L → L ≤ R → ∀ g : ℕ, ⌊L / (n:ℝ)^20⌋₊ ≤ g → ∀ p : ℤ,
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ n →
          ∀ (x : ι → Site) (A : Finset ι), Plane p g x A →
            ¬ (Narrow L x ∧ (A = ∅ ∨ A = univ)) →
            |kernel a b ν x| ≤ (n:ℝ)^(3488 * Fintype.card ι) *
              (double a b ν R * (R/L)^ρ)^Fintype.card ι *
                (fullPrice L (fun i : ↥A => x i) * fullPrice L (fun i : ↥(Aᶜ) => x i)) := by
  obtain ⟨n₀,hn,hp⟩ := split_point h hρ₀ hρ C₀
  refine ⟨n₀,hn,fun n hn' R hR hrec L hL hlr g hg p ι _ _ hd hdn x A hx hw => ?_⟩
  have h₁ : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨J,hj⟩ := Merge.exists_levels (one_lt_pow₀ h₁ (by decide : 20 ≠ 0)) hL
  obtain ⟨y,hy,hy₁,hy₂⟩ := plane_offset A x L
  have hD : Cumulant.Family {(univ : Finset ι).map .some} := by
    refine ⟨by simp, fun C hc => ?_⟩
    rwa [mem_singleton.1 hc, card_map, card_univ]
  have h₂ := hp n hn' R hR hrec L hL hlr J hj ι (by omega) hdn x y (sides A) (hx.region hg)
    hy _ hD (by simp) (fun i => ⟨_,mem_singleton_self _,mem_map.2 ⟨i,mem_univ _,rfl⟩⟩)
    (by simp) (wide_single hy hL hj hw) A (fun i j => (shares_iff i j).1)
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rwa [← kernel_eq, hy₁, hy₂] at h₂

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
