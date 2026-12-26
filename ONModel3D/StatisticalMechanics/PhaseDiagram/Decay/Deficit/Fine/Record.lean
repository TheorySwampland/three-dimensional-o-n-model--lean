module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Energy

/-! The mixed differences at a record. The choice of the release layers and
their geometry are independent of the constants in the amplitude estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x z : ι → Site} {τ d : ι → ℕ}
  {g : ι → ℝ} {P : Param}

/-- The slots with a positive release time are kept as differences, and
`g` is the gain assigned to each slot. -/
structure Plan (x z : ι → Site) (τ d : ι → ℕ) (g : ι → ℝ) (M : ℕ) (L ε : ℝ) (J : ℕ) : Prop where
  time : ∀ k, τ k ≤ J
  gain : ∀ k, 0 ≤ g k
  idle : ∀ k, τ k = 0 → 1 ≤ g k
  side : ∀ k, 0 < τ k → 1 ≤ d k ∧ d k ≤ M ^ τ k ∧ ∀ u, Even (z k u) ∧ |z k u| ≤ (d k:ℤ)
  joined : ∀ k, 0 < τ k → √((d k:ℝ) / ((M ^ τ k:ℕ):ℝ)) ≤ g k
  earlier : ∀ k t, t < τ k → 1 ≤ g k * (L / M ^ t) ^ (25:ℕ)
  clear : ∀ t, ∀ k ∈ pending τ t, Clear x z (Count.gap M L ε (t+1)) k

theorem Plan.price (p : Plan x z τ d g P.M P.L P.ε P.J) (hP : P.Fits) :
    Price P τ (charge P τ d) g (96 * (P.K:ℝ)^5) := by
  have hk : (1:ℝ) ≤ P.K := by exact_mod_cast hP.K
  refine ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk), p.time, ?_, p.gain,
    p.idle, fun k hk => ?_, p.earlier⟩
  · intro k; unfold charge fee; positivity
  · exact mul_le_mul_of_nonneg_left (p.joined k hk) (by positivity)

theorem norm_power {ε c : ℝ} {a n m r : ℕ} (hg : Large ε c a n) (hm : m ≤ n) (hr : r ≤ m) :
    (2 * (96 * ((a*m:ℕ):ℝ)^5)) ^ r ≤ (n:ℝ) ^ (11*m) := by
  have hn := hg.base
  have hn1 : (1:ℝ) ≤ n := by linarith
  have ha : (a:ℝ) ≤ n := by nlinarith [hg.order]
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have h : 2 * (96 * ((a*m:ℕ):ℝ)^5) ≤ (n:ℝ)^11 := by
    push_cast
    calc _ = 192 * ((a:ℝ) * m)^5 := by ring
      _ ≤ (n:ℝ) * ((n:ℝ) * n)^5 := by gcongr; linarith
      _ = _ := by ring
  exact (pow_le_pow_left₀ (by positivity) h r).trans
    ((pow_mul (n:ℝ) 11 r).symm.trans_le (pow_le_pow_right₀ hn1 (Nat.mul_le_mul_left 11 hr)))

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {β C : ℝ}
  {ε c L b ρ Z₀ : ℝ} {a n J m : ℕ} {D : Finset (Finset (Option ι))}

/-- The product of the initial cumulants with all retained differences at once. -/
theorem record_bound (h : Setting β ν i j) (hg : Large ε c a n)
    (hP : (choice ε c a n m J L b ρ).Fits) (hS : (choice ε c a n m J L b ρ).Small)
    (I : Input β i j ν C (choice ε c a n m J L b ρ))
    (h₀ : ∀ y, link ν.toMeasure (amp i j y) (amp i j y) ≤ C * (choice ε c a n m J L b ρ).size 0 ^ 2)
    (hρ : 1 ≤ ρ) (hJ : (((n^20:ℕ):ℝ)) ^ J ≤ L) (hm : m ≤ n) (hd : 26 * Fintype.card ι ≤ m)
    (hD : Family D) (hc : ∀ k, ∃ B ∈ D, some k ∈ B) (hl : ∑ B ∈ D, #B ≤ m)
    (p : Plan x z τ d g (n^20) L ε J)
    (hw : ∀ t s, Reach (frame (choice ε c a n m J L b ρ) x ∅) 0 J (initial D) t s →
      cost ((n^20:ℕ):ℝ) L ρ ε J t s ≤ Z₀) :
    |alt (pending τ 0) (fun U => sample i j ν (fun _ => 0) D (shifted x z U))| ≤
      (n:ℝ) ^ (59*m) * b ^ Fintype.card ι * (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * Fintype.card ι) *
        Z₀ * ∏ k, g k := by
  have hs := Current.signed h.state
  have ht := view_zero hs.1 hP I (fun z => Ratio.Trace.Shift.stationary hs.1 z) x z
  have he := sample_le I hP hS hs.2.1 h₀ hρ hJ hd hD hc hl (p.price hP) p.side p.clear ht hw
  have hn : 0 < (n:ℝ) := by linarith [hg.base]
  have hL : 0 < L := hP.L
  have hb : 0 < b := hP.β
  have hz : 0 ≤ Z₀ := le_trans (by unfold cost; positivity) (hw 0 _ .start)
  have hp : 0 ≤ ∏ k, g k := prod_nonneg fun k _ => p.gain k
  refine he.trans ((record_price hg hP hm hc hl (by dsimp [choice]; positivity)).trans ?_)
  dsimp only [choice]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_power hg hm (by omega : Fintype.card ι ≤ m)) hp) hz)
      (by positivity)) ?_
  rw [show 59*m = 48*m + 11*m by ring, pow_add]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
