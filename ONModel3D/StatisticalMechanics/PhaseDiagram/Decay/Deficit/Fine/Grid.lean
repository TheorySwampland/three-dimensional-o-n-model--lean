module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Cost

/-! A single anchor confines a translated tuple to a cube on the diameter grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} {R k : ℕ} {x : ι → Site} {g : Site}

def corner (R k : ℕ) (g : Site) : Site := fun c => g c * side (8*R) k

theorem Slice.center (h : Slice R k x) (hR : 1 ≤ R) {a : ι}
    (hg : Cumulant.Count.cell (8*R) k (x a) = g) (i : ι) (c : Fin 3) :
    |(x i c:ℝ) - corner R k g c| ≤ 32 * width R k := by
  subst g
  have hp := side_pos (by omega : 1 ≤ 8*R) h.grid
  have hm := Int.emod_nonneg (x a c) hp.ne'
  have ht := Int.emod_lt_of_pos (x a c) hp
  have hr := abs_le.mp (h.near i a c)
  have hs := side_le (by omega : 1 ≤ 8*R) h.grid
  rw [width_mul] at hs
  have he : x a c - corner R k (Cumulant.Count.cell (8*R) k (x a)) c =
      x a c % (side (8*R) k:ℤ) := by
    unfold corner Cumulant.Count.cell
    rw [Int.emod_def,mul_comm]
  rw [← he] at hm ht
  have h₁ : (0:ℝ) ≤ (x a c:ℝ) - corner R k (Cumulant.Count.cell (8*R) k (x a)) c :=
    by exact_mod_cast hm
  have h₂ : (x a c:ℝ) - corner R k (Cumulant.Count.cell (8*R) k (x a)) c < side (8*R) k :=
    by exact_mod_cast ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [DecidableEq ι]

theorem shift_inj (z : ι → Site) (U : Finset ι) :
    Function.Injective fun x => shifted x z U := by
  simp only [shifted_eq_add]
  exact add_left_injective _

variable [Fintype ι]

/-- The data held fixed in the operator estimate. -/
structure Data (n R : ℕ) (b ρ : ℝ) (D : Finset ι) (d : ι → ℕ) (z : ι → Site)
    (f : (ι → Site) → ℝ) : Prop where
  budget : Budget 32 n
  order : 2 ≤ Fintype.card ι
  size : Fintype.card ι ≤ n
  radius : 1 ≤ R
  base : 0 < b
  exponent : ρ ≤ 1.0001
  side : ∀ i ∈ D, 1 ≤ d i ∧ d i ≤ R
  step : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ)
  point : ∀ L : ℝ, 1 ≤ L → L ≤ R →
    Pointwise ((n:ℝ)^20) L (amount n (Fintype.card ι) R L b ρ) f

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
