module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Probe
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Room

/-! Set the number of ordinary labels before increasing the smoothing order for the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant Cumulant.Model
open Mirror.Merge (Levels)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x z : ι → Site} {τ d : ι → ℕ}
  {g : ι → ℝ} {P : Param} {p : ℤ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {β C : ℝ}
  {ε c L b ρ Z₀ : ℝ} {a n J m q : ℕ} {Z : SpinConfiguration N → ℝ}

/-- The smoothing order and norm are those of the longer list. The tower
only has to count the labels of the shorter list. -/
def short (P : Param) (m : ℕ) : Param := { P with d := m }

theorem fits_short (hp : P.Fits) (hm : 1 ≤ m) (hd : m ≤ P.d) : (short P m).Fits :=
  ⟨hm,hp.K,hp.three,hp.order,(Nat.mul_le_mul_left _ hd).trans hp.label,hp.L,hp.β,hp.ρ,hp.ε,
    hp.one,hp.norm,hp.gain⟩

theorem input_short (I : Input β i j ν C P) (m : ℕ) : Input β i j ν C (short P m) :=
  ⟨I.setting,I.spread_nonneg,I.spread,I.norm⟩

theorem rated_short :
    rated (short (choice ε c a n (m*q) J L b ρ) m) (a*m) =
      choice ε (c*(q:ℝ)^6) a n m J L b ρ := by
  unfold rated short choice
  simp only [Nat.cast_mul]
  congr 1
  ring

theorem large_mul (hg : Large ε c a n) (hq : 2 ≤ q)
    (hn : c*(q:ℝ)^6*(a:ℝ)^6 ≤ n) : Large ε (c*(q:ℝ)^6) a n := by
  have hc := hg.big
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  exact ⟨hg.ε_pos,hg.ε_le,hg.high,
    hc.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hq')),
    hg.base,hg.source,hn,hg.order,hg.ratio⟩

omit [DecidableEq ι] in
theorem room (hp : (choice ε c a n (m*q) J L b ρ).Fits)
    (hh : 2 ≤ q) (hε : ε ≤ 1/4) (hc : 1125 ≤ c) (hm : 1 ≤ m)
    (hr : 2*Fintype.card ι ≤ m) (hl : Levels ((n:ℝ)^20) L J) :
    Room (short (choice ε c a n (m*q) J L b ρ) m) ι := by
  refine ⟨?_,?_,hε,hr,Mirror.Merge.mass_budget hc hp.K⟩
  · exact (Nat.mul_le_mul_left 24 (show m + 1 ≤ m*q from by
      have := Nat.mul_le_mul_left m hh
      omega)).trans hp.label
  simpa only [short,choice,Nat.cast_pow] using hl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
