module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee.Tail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Point

/-! Uniform powers for the terminal radius, the clipped amplitudes and the relative errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee

open Finset

variable {n d m J a : ℕ} {b X Z ε c L Y ρ : ℝ}

open Cumulant (initial branch)
open Cumulant.Model (Param Large choice)
open Merge (Levels scale width errors)
open Signed (terminal)

variable {ι : Type} [Fintype ι] {D : Finset (Finset (Option ι))}

theorem radius_le {P : Param} (h : P.Fits) (hj : Levels P.M P.L P.J) :
    Touch.radius P ≤ ⌊P.L / P.M⌋₊ := by
  have hM : (1:ℝ) ≤ P.M := hj.base.le
  by_cases hz : P.J = 0
  · simp [Touch.radius,hz]
  have hl : 3 * (P.d:ℝ) ≤ P.M := by
    exact_mod_cast (show 3 * P.d ≤ P.M by have := h.label; omega)
  have hx : (P.M:ℝ) * (P.M:ℝ) ≤ (P.M:ℝ)^60 := by
    rw [← sq]
    exact pow_le_pow_right₀ hM (by decide)
  refine Nat.le_floor ((le_div_iff₀ h.M_pos).2 ?_)
  rw [Touch.radius,ite_eq_right hz]
  push_cast
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans hx) (by positivity)).trans
      (hj.room P.J (mem_Icc.2 ⟨by omega,le_rfl⟩))

theorem amplitude (hg : Large ε c a n) (hd : d ≤ n)
    (hp : (choice ε c a n d J L Y ρ).Fits) :
    let P := choice ε c a n d J L Y ρ
    16 * (P.M:ℝ) * P.Λ^3 ≤ (n:ℝ)^42 := by
  let P := choice ε c a n d J L Y ρ
  have hn : 16 ≤ (n:ℝ) := by linarith [hg.base]
  have hΛ : P.Λ ≤ (n:ℝ)^7 := hg.norm_le hd
  have hp' : 1 ≤ P.Λ := hp.one
  have hM : (P.M:ℝ) = (n:ℝ)^20 := by change ((n^20:ℕ):ℝ) = _; push_cast; rfl
  change 16 * (P.M:ℝ) * P.Λ^3 ≤ _
  rw [hM]
  calc
    _ ≤ (n:ℝ) * (n:ℝ)^20 * ((n:ℝ)^7)^3 := by gcongr
    _ = _ := by ring

theorem terminal_eq (P : Param) (m : ℕ) (Z : ℝ) :
    terminal P m Z = (16 * P.M * P.Λ^3 * P.β)^m * width P m P.J * Z := by
  rw [terminal, Merge.weightCap, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
  ring

theorem terminal_le (hg : Large ε c a n) (hd : d ≤ n)
    (hp : (choice ε c a n d J L Y ρ).Fits)
    (hj : Levels ((n:ℝ)^20) L J) (hρ : ρ ≤ 1.0001) (hz : 0 ≤ Z) (m : ℕ) :
    terminal (choice ε c a n d J L Y ρ) m Z ≤ (n:ℝ)^(2482*m) * Y^m * Z := by
  let P := choice ε c a n d J L Y ρ
  have hn : 1 ≤ (n:ℝ) := by linarith [hg.base]
  have hM : (P.M:ℝ) = (n:ℝ)^20 := by change ((n^20:ℕ):ℝ) = _; push_cast; rfl
  have hy : 0 < Y := hp.β
  have hΛ : 1 ≤ P.Λ := hp.one
  have hw : width P m P.J ≤ (n:ℝ)^(2440*m) := by
    rw [width,hM]
    exact Merge.last_power hn hp.ρ hρ hj
  have h₀ : 0 ≤ width P m P.J := by
    have : 0 < P.L := hp.L
    unfold width
    positivity
  have h₁ : 16 * (P.M:ℝ) * P.Λ^3 ≤ (n:ℝ)^42 := amplitude hg hd hp
  change terminal P m Z ≤ _
  rw [terminal_eq]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul (pow_le_pow_left₀ (by change 0 ≤ _ * Y; positivity)
    (mul_le_mul_of_nonneg_right h₁ hy.le) m) hw h₀ (by positivity)).trans_eq ?_) hz
  rw [mul_pow, ← pow_mul, show 2482*m = 42*m + 2440*m by ring, pow_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee
end
