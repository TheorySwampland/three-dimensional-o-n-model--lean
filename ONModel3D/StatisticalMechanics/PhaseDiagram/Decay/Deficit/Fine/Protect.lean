module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Release
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Telescope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Cross

/-! Slots isolated in all nine projections. For the full box we can keep only
these differences and charge any one blocked projection to the position sum.
No displaced slot can affect a close pair or block another update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant Cumulant.Model
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ι : Type} [DecidableEq ι] {x z : ι → Site} {g : ℝ} {i : ι}
  {P : Param} {H : Finset ι} {s : State ι} {D : Finset (Finset (Option ι))} {l t : ℕ}

/-- Isolation is tested before expanding any of the two-point differences. -/
def Clear (x z : ι → Site) (g : ℝ) (i : ι) : Prop :=
  ∀ (U : Finset ι) (k : ι), k ≠ i → ∀ n, IsFace n →
    g ≤ |((n.ht (shifted x z U i) - n.ht (shifted x z U k) : ℤ) : ℝ)|

theorem Clear.mono {g' : ℝ} (h : Clear x z g i) (hg : g' ≤ g) : Clear x z g' i :=
  fun U k hk n hn => hg.trans (h U k hk n hn)

theorem Clear.apart (h : Clear x z g i) (C : Finset (Option ι)) : Apart x ∅ g C i := by
  refine ⟨Normal.axis 0, .inl ⟨0,rfl⟩, fun k hk _ => ?_, fun _ => .inl (by simp)⟩
  simpa only [shifted_empty] using h ∅ k hk (.axis 0) (.inl ⟨0,rfl⟩)

/-- The first coordinate already prevents every meeting before the release. -/
theorem Clear.far (h : Clear x z (P.gap l) i) (hP : P.Fits)
    {j : ℕ} (hj : j ≤ l) {k : ι} (hk : k ≠ i) :
    ¬ Near ((P.M:ℝ)^j) (x i) (x k) := by
  intro hn
  have ha := h ∅ k hk (.axis 0) (.inl ⟨0,rfl⟩)
  rw [shifted_empty] at ha
  change P.gap l ≤ |((2 * x i 0 - 2 * x k 0 : ℤ) : ℝ)| at ha
  rw [← mul_sub, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_two] at ha
  have hM : (3:ℝ) ≤ P.M := by exact_mod_cast hP.three
  have h1 : (1:ℝ) ≤ P.M := by linarith
  have h2 : (2:ℝ) < (P.M:ℝ)^10 := lt_of_lt_of_le (by linarith : (2:ℝ) < P.M)
    (le_self_pow₀ h1 (by norm_num))
  have h3 : 2 * (P.M:ℝ)^j < P.gap l := by
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity : 0 ≤
      (P.M:ℝ)^10 * (P.M:ℝ)^l) (hP.power l))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hj) zero_le_two)
      (mul_lt_mul_of_pos_right h2 (by positivity))
  exact (not_le_of_gt h3) (ha.trans (mul_le_mul_of_nonneg_left (hn 0) zero_le_two))

theorem Clear.free (h : Clear x z (P.gap (t+1)) i) (hP : P.Fits) (hD : Family D)
    (hc : ∃ C ∈ D, some i ∈ C) (hr : Reach (frame P x ∅) 0 P.J (initial D) t s) :
    State.Free (frame P x ∅) (t+1) s i := by
  let p : Option ι → Prop := (· = some i)
  have ha : ∃ C ∈ D, Count.Crosses p C := by
    obtain ⟨C,hC,hi⟩ := hc
    have h1 := hD.two C hC
    have h2 := card_erase_add_one hi
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < #(C.erase (some i)) by omega)
    exact ⟨C,hC,⟨_,hi,rfl⟩,q,(mem_erase.mp hq).2,(mem_erase.mp hq).1⟩
  have hp (j) (hj : j ≤ t+1) (u v : ι) (hn : Near ((P.M:ℝ)^j) (x u) (x v)) :
      p (some u) ↔ p (some v) := by
    simp only [p, Option.some.injEq]
    constructor
    · rintro rfl
      exact by_contra fun hv => h.far hP hj hv hn
    · rintro rfl
      exact by_contra fun hu => h.far hP hj hu fun c => by
        rw [Int.cast_sub, abs_sub_comm, ← Int.cast_sub]
        exact hn c
  obtain ⟨C,hC,⟨q,hq,hqi⟩,-⟩ := Count.Crosses.reach hr hp ha
  change q = some i at hqi
  exact ⟨C,hC,hqi ▸ hq,h.apart C⟩

/-- Every update chosen at the base positions works for all current choices. -/
theorem apart_shifted (hc : ∀ k ∈ H, Clear x z g k)
    {C : Finset (Option ι)} (ha : Apart x ∅ g C i) {U : Finset ι} (hu : U ⊆ H) :
    Apart (shifted x z U) ∅ g C i := by
  obtain ⟨n,hn,h,-⟩ := ha
  refine ⟨n,hn,fun k hk hkC => ?_,fun _ => .inl (by simp)⟩
  by_cases hi : i ∈ U
  · exact hc i (hu hi) U k hk n hn
  by_cases hk' : k ∈ U
  · rw [Int.cast_sub, abs_sub_comm, ← Int.cast_sub]
    exact hc k (hu hk') U i hk.symm n hn
  simpa only [shifted, ite_eq_right hi, ite_eq_right hk'] using h k hk hkC

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
