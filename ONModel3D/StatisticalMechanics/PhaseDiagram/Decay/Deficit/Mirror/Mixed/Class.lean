module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Narrow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Dyadic

/-! Diameter classes in a cube centered at an arbitrary position. The global record
radius remains fixed as the cube size varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open MeasureTheory
open Cumulant.Count (Narrow level level_le level_far kernel one_le_scale last_scale grid
  side side_le side_pos card_grid)

variable {ι : Type} {W k : ℕ} {a : ι} {x : ι → Site} {o : Site}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β ρ : ℝ}

/-- It suffices to bound differences. The centers do not have to be near the origin. -/
theorem level_narrow (h : Narrow W x) : Narrow (W / 2 ^ level W x) x := by
  classical
  exact Nat.findGreatest_spec (P := fun l => Narrow (W / 2 ^ l) x) (Nat.zero_le _)
    (by simpa using h)

/-- The cell of a designated anchor, relative to its own box center. -/
def anchor (W k : ℕ) (o : Site) (a : ι) (x : ι → Site) : Site :=
  Cumulant.Count.cell W k (x a - o)

theorem anchor_mem (hW : 1 ≤ W) (hk : k ≤ Nat.log 2 W)
    (h : ∀ c, |(x a c : ℝ) - o c| ≤ W) : anchor W k o a x ∈ grid k :=
  Cumulant.Count.cell_mem hW hk fun c => by simpa using h c

theorem anchor_box (hW : 1 ≤ W) (hk : k ≤ Nat.log 2 W)
    (h : Narrow (W / 2^k) x) (a : ι) (o : Site) (i : ι) (c : Fin 3) :
    |(x i c : ℝ) - ((o c + anchor W k o a x c * side W k : ℤ) : ℝ)| ≤ 4 * (W / 2^k) := by
  have h₁ := abs_le.1 (h i a c)
  have h₂ := Int.emod_nonneg (x a c - o c) (side_pos hW hk).ne'
  have h₃ := Int.emod_lt_of_pos (x a c - o c) (side_pos hW hk)
  have he : x a c = o c + anchor W k o a x c * side W k + (x a c - o c) % side W k := by
    have h₄ := Int.mul_ediv_add_emod (x a c - o c) (side W k)
    unfold anchor Cumulant.Count.cell
    rw [Pi.sub_apply, mul_comm, add_assoc, h₄]
    omega
  have he' := congrArg (fun t : ℤ => (t:ℝ)) he
  rw [Int.cast_add] at he'
  have h₄ : (0:ℝ) ≤ (((x a c - o c) % side W k : ℤ):ℝ) := by exact_mod_cast h₂
  have h₅ : (((x a c - o c) % side W k : ℤ):ℝ) ≤ side W k := by exact_mod_cast h₃.le
  have h₆ := side_le hW hk
  exact abs_le.2 ⟨by linarith,by linarith⟩

theorem level_wide {n : ℕ} (hn : 2 ≤ n) (hk : k ≤ Nat.log 2 W)
    (hw : (n:ℝ)^20 ≤ W / 2^k) (he : level W x = k) :
    ∃ i j c, (W:ℝ) / 2^k < |(x i c : ℝ) - x j c| := by
  have h₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : level W x < Nat.log 2 W := by
    rw [he]
    refine lt_of_le_of_ne hk fun e => ?_
    rw [e] at hw
    exact (not_lt.2 ((h₂.trans (le_self_pow₀ (by linarith) (by decide : 20 ≠ 0))).trans hw))
      (last_scale W)
  simpa only [he] using level_far h₁

/-- The class estimate without the optional thin-layer gains. -/
theorem cube_sum (h : Setting β ν i j) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, ∃ C ≥ (1:ℝ), 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ L : ℝ, 1 ≤ L → L ≤ R →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ n →
          ι → ∀ (o : Site) (X : Finset (ι → Site)), (∀ x ∈ X, ∀ l c, |(x l c:ℝ) - o c| ≤ 4*L) →
            ((n:ℝ)^20 ≤ L → ∀ x ∈ X, ∃ u v c, L < |(x u c : ℝ) - x v c|) →
              ∑ x ∈ X, kernel i j ν x ^ 2 ≤
                (C*n)^(3006 * Fintype.card ι) * (double i j ν R * (R/L)^ρ)^(2*Fintype.card ι) *
                  L^(3*Fintype.card ι) := by
  obtain ⟨n₀,C,_,hc,hc'⟩ := Cumulant.Count.class_sum h hρ₀ hρ C₀
  refine ⟨max 2 n₀,C,hc,le_max_left _ _,fun n hn R hR hrec L hl hlr ι _ _ hd hdn a o X hx hw => ?_⟩
  have ht (x) (he : x ∈ X) : (o 0:ℝ) - 5*L < x a 0 ∧ (x a 0:ℝ) ≤ ((o 0:ℝ)-5*L) + 9*L := by
    have := abs_le.1 (hx x he a 0)
    constructor <;> linarith
  have hp := hc' n ((le_max_right _ _).trans hn) R hR hrec L hl hlr ι hd hdn univ a
    (fun _ => (o 0:ℝ) - 5*L) L (9*L) hl (by linarith) o X hx (by simp) ht hw
  have h₁ : 0 < L := zero_lt_one.trans_le hl
  rw [div_self h₁.ne', min_self, min_eq_left ((one_le_div h₁).2 (by linarith)),
    Real.one_rpow, Real.one_rpow, one_mul, mul_one] at hp
  exact hp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
