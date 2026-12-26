module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Sum.Linked
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Result

/-! Only samples with nonzero weight need to satisfy the geometric separation test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory
open Price renaming coarse → cutTo
open Cumulant.Count (kernel)
open Table.Partition (Within)
open Box (ends shifted)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {C Y ε b : ℝ} {W R g l k K : ℕ}

variable {B f n : ℕ} {A : Layout B f} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z u : Tag f n → Mark}
  {Z : Finset (Tag f n → Mark)} {a : ℕ}

theorem slice_bound (K : ℕ) (b : ℝ) :
    ∃ N₀ : ℕ, ∀ {B f n g W R k l : ℕ} {A : Layout B f} {ε C Y : ℝ}
      {r : Fin n → Fin B} {D : Finset (Tag f n)} (ξ : Tag f n → Site),
      N₀ * W ≤ R → Rough.Scales g W R slack → A.Good g W R k K ε b → 0 ≤ ε →
      2 < #D → Size l (R/W) → Block.Input i j ν (l^4) W g C Y → Marked i j ν l W R g Y →
      2 * #D ≤ l → |Resample.slice A i j ν R K W r D ξ| * bonus (R/W)^#(sets A (R/W) D ξ) ≤
        Test.charge i j ν R (l^4) W C Y b slack ε #D ^ #D := by
  obtain ⟨N₀,h₀⟩ := geometry K b
  refine ⟨N₀,?_⟩
  intro B f n g W R k l A ε C Y r D ξ hR hs h he hD hh hI hm hd
  have hb := zero_le_one.trans h.shift.one_le
  have ht := pow_nonneg (zero_le_one.trans (bonus_one hs.ratio)) #(sets A (R/W) D ξ)

  have hv := (Resample.plain h hs.w_one r ξ D).collect hb
    (fun z => connected i j ν R A.p (A.w ∘ r) z D * bonus (R/W)^#(sets A (R/W) D ξ))
    (P := Test.rate i j ν R (l^4) W C Y #D ^ #D)
    (fun _ _ hz hf hn => connected_sum hf h hh hI hm hd
      (fun z hy π hπ => h₀ hR hs h hD (hz hy) (hn z hy) π hπ))
  simp only [← mul_assoc,← sum_mul,abs_mul,abs_of_nonneg ht] at hv
  refine hv.trans ?_
  rw [Test.charge,mul_pow]
  exact mul_le_mul_of_nonneg_right (Test.product hs h he r D)
    (pow_nonneg (Test.rate_nonneg _ _ _ _ _ _ _ _ _) _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
