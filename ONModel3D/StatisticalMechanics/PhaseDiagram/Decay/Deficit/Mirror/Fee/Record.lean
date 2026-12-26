module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee.Point

/-! L9 at a fast record. The order, support and exceptional depth parameters of the signed insertions are unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee

open Finset

variable {n d m J a : ℕ} {b X Z ε c L Y ρ : ℝ}

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Signed (Track)
open Merge (Wide Levels)
open Cumulant (Family)
open Cumulant.Model (choice)
open Cumulant.Count (fullPrice)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {β : ℝ}

/-- The signed estimate for an arbitrary family of wide blocks at one physical scale. -/
def Input (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (n J : ℕ) (L Y : ℝ) : Prop :=
  ∀ (ι κ α : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq α] [Zero α] (R : Insert.Rule ι α) (M : Sheet.Motion R)
    (T : Track κ (Touch.Choice R)) (hit : ι → Finset κ) (v : Normal) (u w : ι → ℤ),
    Touch.Space M hit T v u w ⌊L / (n:ℝ)^20⌋₊ → Touch.Link M hit T →
    (∀ z, T.weight z = ∏ l, R.weight l (z.val l)) → Source.Steep ν v →
    Compatible T ((n:ℝ)^20) L J → ∀ (D : Finset (Finset (Option κ))), Family D →
    (∀ B ∈ D, none ∉ B) → (∀ a, ∃ B ∈ D, some a ∈ B) → (∑ B ∈ D, #B) ≤ Fintype.card κ →
    Wide ((n:ℝ)^20) J T.y D → ∀ d : ℕ, 1 ≤ Fintype.card κ → 2*Fintype.card κ ≤ d → d ≤ n →
    ∀ b : ℝ, (∑ z, |T.weight z|) ≤ b →
    |T.initial i j ν D| ≤ (n:ℝ)^(3493 * Fintype.card κ) * Y^Fintype.card κ *
      fullPrice L T.y * gain n d b (Insert.price R univ)

theorem record (h : Setting β ν i j) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 2000 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ L : ℝ, 1 ≤ L → L ≤ R →
      ∀ J, Levels ((n:ℝ)^20) L J → Input i j ν n J L (double i j ν R * (R/L)^ρ) := by
  let ε : ℝ := 1/10^6
  obtain ⟨c,C,a,n₀,hc,h₀⟩ := Cumulant.Model.record_input h (ε := ε)
    (by unfold ε; norm_num) (by unfold ε; norm_num) (zero_le_one.trans hρ) (by linarith) C₀ 1125
  refine ⟨max 2000 n₀,le_max_left _ _,fun n hn R hR hrec L hL hl J hj
    ι κ α _ _ _ _ _ _ Q M T hit v u w hspace hlink hw hn' hcomp
    D hD hnone hcov hsum hwide d hm hd hdn b hwt => ?_⟩
  have hn₂ : 2000 ≤ (n:ℝ) := by exact_mod_cast (le_max_left 2000 n₀).trans hn
  obtain ⟨hg,hr⟩ := h₀ n ((le_max_right _ _).trans hn)
  obtain ⟨hp,hsmall,I,hzero,hj'⟩ := hr R hR hrec L J d hl hj.low (by omega) hdn
  let P := choice ε c a n d J L (double i j ν R * (R/L)^ρ) ρ
  have hM : (P.M:ℝ) = (n:ℝ)^20 := by change ((n^20:ℕ):ℝ) = _; push_cast; rfl
  have hl' : Levels P.M P.L P.J := by rw [hM]; exact hj
  have ht : Compatible T P.M P.L P.J := by rw [hM]; exact hcomp
  have hd' : Fintype.card κ ≤ P.d := by change Fintype.card κ ≤ d; omega
  have hbig : 15 ≤ (P.M:ℝ) := by
    rw [hM]
    exact le_trans (by linarith : 15 ≤ (n:ℝ)) (le_self_pow₀ (by linarith) (by decide))
  have hwide' : Wide P.M P.J T.y D := by rw [hM]; exact hwide
  have hrad : Touch.radius P ≤ ⌊L / (n:ℝ)^20⌋₊ := by rw [← hM]; exact radius_le hp hl'
  have hsign := Current.signed h.state
  have hs := hspace.bound hlink hw hrad hsign.1 hn'
    (ht.setup hp (by change (1:ℝ)/10^6 ≤ 1/4; norm_num) hl') hsign.2.1 hp I hzero hj'
    (Merge.mass_budget hc hp.K) hd' hD hnone hcov (hsum.trans hd')
    (weight_cost hp hl' hbig hL rfl hρ' hd' hD hnone hcov hwide') (cut_level hn₂ hdn) hwt
  have hz : 0 ≤ (P.M:ℝ)^(50*Fintype.card κ) * fullPrice P.L T.y := by
    unfold fullPrice
    positivity
  exact hs.trans ((record_price hg hn₂ hp hsmall hj hρ hρ' hm hd hdn hsum hz
    (sum_nonneg fun _ _ => abs_nonneg _) hwt (Insert.price_nonneg Q univ)).trans_eq
      (total_cost hM _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee
end
