module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Side

/-! The grouped estimate with the two position factors separated. The separating cut
need not consist of complete blocks of the cumulant partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open MeasureTheory
open Cumulant (Family cum)
open Cumulant.Count (fullPrice)
open Merge (Offset Region Levels Wide shares)

variable {ι : Type} {x y : ι → Site} {U : ι → List (Finset ι)} {L : ℝ}

theorem offset_mono (h : Offset (3*L) x y U) (hL : 1 ≤ L) : Offset L x y U :=
  ⟨h.same,fun i j hs n hn => le_trans (by linarith) (h.far i j hs n hn)⟩

/-- A block meeting more than one group is automatically wide at the auxiliary positions. -/
theorem wide_of_groups (h : Offset (3*L) x y U) (hL : 1 ≤ L)
    {M : ℝ} {J : ℕ} (hj : Levels M L J) {D : Finset (Finset (Option ι))}
    (hd : ∀ C ∈ D, ∃ i j, some i ∈ C ∧ some j ∈ C ∧ ¬ shares U i j) : Wide M J y D := by
  intro _ C hc
  obtain ⟨i,j,hi,hj',hne⟩ := hd C hc
  have he := h.far i j hne (.axis 0) (.inl ⟨0,rfl⟩)
  change 3 * L ≤ |((2 * y i 0 - 2 * y j 0 : ℤ) : ℝ)| at he
  rw [← mul_sub, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, abs_mul, abs_two] at he
  exact ⟨i,j,0,hi,hj',hj.low.trans_lt (by linarith)⟩

variable {N : ℕ+} {a b : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β ρ : ℝ}

/-- One price for each side, for an arbitrary family of wide cumulants. -/
theorem split_point (h : Setting β ν a b) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double a b ν) ρ C₀ R →
      ∀ L : ℝ, 1 ≤ L → L ≤ R → ∀ J, Levels ((n:ℝ)^20) L J →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 1 ≤ Fintype.card ι → Fintype.card ι ≤ n →
          ∀ (x y : ι → Site) (U : ι → List (Finset ι)), Region ((n:ℝ)^20) L x U →
            Offset (3*L) x y U → ∀ D : Finset (Finset (Option ι)), Family D →
              (∀ C ∈ D, none ∉ C) → (∀ i, ∃ C ∈ D, some i ∈ C) →
              (∑ C ∈ D, #C) ≤ Fintype.card ι → Wide ((n:ℝ)^20) J y D →
              ∀ A : Finset ι, (∀ i j, shares U i j → (i ∈ A ↔ j ∈ A)) →
                |∏ C ∈ D, cum ν.toMeasure (fun j => j.elim (fun _ => 0) fun j => amp a b (x j)) C| ≤
                  (n:ℝ)^(3488 * Fintype.card ι) * (double a b ν R * (R/L)^ρ)^Fintype.card ι *
                    (fullPrice L (fun i : ↥A => y i) * fullPrice L (fun i : ↥(Aᶜ) => y i)) := by
  obtain ⟨n₀,hn,hp⟩ := Merge.grouped_point h hρ₀ hρ C₀
  refine ⟨n₀,hn,fun n hn R hR hrec L hl hlr J hj ι _ _ hd hdn x y U hx hy D hD hnone hcov
    hsum hwide A ha => ?_⟩
  have hb := (Growth.profile h.state h.ne).double_pos R
  have hL := zero_lt_one.trans_le hl
  refine (hp n hn R hR hrec L hl hlr J hj ι hd hdn x y U hx (offset_mono hy hl) D hD
    hnone hcov hsum hwide).trans ?_
  exact mul_le_mul_of_nonneg_left ((closed_of_offset hy hL ha).price_le hl) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
