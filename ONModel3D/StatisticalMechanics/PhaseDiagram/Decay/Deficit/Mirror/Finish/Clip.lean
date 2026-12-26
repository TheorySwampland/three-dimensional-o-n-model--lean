module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish.Expand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Cut

/-! Clipping an ordinary moment at a common multiple of the individual sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish

open Finset

open MeasureTheory

variable {ι : Type} [DecidableEq ι] {A B : Finset (Finset ι)} {D : Finset ι}

open Cumulant (Tame Mom Size clip mean_prod)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : ι → Ω → ℝ} {H : ι → ℝ} {d k : ℕ} {τ : ℝ}

def bounded (τ : ℝ) (H : ι → ℝ) (G : ι → Ω → ℝ) (i : ι) : Ω → ℝ :=
  clip (τ * H i) (G i)

def tail (k : ℕ) := 2 * Real.exp (-(k:ℝ)/2)

theorem tail_pos (k : ℕ) : 0 < tail k := by unfold tail; positivity

/-- The individual scales on a set of endpoints. -/
structure Regular (μ : Measure Ω) (G : ι → Ω → ℝ) (H : ι → ℝ) (D : Finset ι) : Prop where
  tame : ∀ i ∈ D, Tame (G i)
  pos : ∀ i ∈ D, 0 < H i
  mom : ∀ i ∈ D, Mom μ (H i) (G i)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem Regular.subset (h : Regular μ G H D) {C : Finset ι} (hc : C ⊆ D) :
    Regular μ G H C :=
  ⟨fun i hi => h.tame i (hc hi),fun i hi => h.pos i (hc hi),fun i hi => h.mom i (hc hi)⟩

omit [DecidableEq ι] in
theorem Regular.cap (h : Regular μ G H D) (hτ : 0 ≤ τ) :
    Regular μ (bounded τ H G) H D :=
  ⟨fun i hi => (h.tame i hi).clip _, h.pos,
    fun i hi => (h.mom i hi).clip (h.tame i hi) (mul_nonneg hτ (h.pos i hi).le)⟩

omit [DecidableEq ι] in
theorem Regular.abs_moment (h : Regular μ G H D) (hd : 2 ≤ d) (hc : #D ≤ d) :
    |moment μ G D| ≤ ∏ i ∈ D, d * H i := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he := mean_prod D (H := fun i => d * H i) hc h.tame
    (fun i hi => mul_pos hd' (h.pos i hi))
    (fun i hi => (h.mom i hi).size (h.tame i hi) (h.pos i hi).le hd)
  simp only [← abs_prod] at he
  exact abs_integral_le_integral_abs.trans he

theorem Regular.excess (h : Regular μ G H D) (hd : 2 ≤ d) (hc : #D ≤ d)
    (hτ : (1 + (k:ℝ)) * d * 3 ≤ τ) {i : ι} (hi : i ∈ D) :
    (∫ ω, |G i ω - bounded τ H G i ω| * ∏ j ∈ D.erase i, |G j ω| ∂μ) ≤
      tail k * ∏ j ∈ D, d * H j := by
  let F := fun ω => G i ω - bounded τ H G i ω
  let U := Function.update G i F
  let V := Function.update (fun j => d * H j) i (tail k * (d * H i))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h₁ : ∀ j ∈ D, Tame (U j) := by
    intro j hj
    by_cases he : j = i
    · rw [he, show U i = F from Function.update_self ..]
      exact (h.tame i hi).sub ((h.tame i hi).clip _)
    · rw [show U j = G j from Function.update_of_ne he ..]
      exact h.tame j hj
  have h₂ : ∀ j ∈ D, 0 < V j := by
    intro j hj
    unfold V
    by_cases he : j = i
    · rw [he, Function.update_self]
      exact mul_pos (tail_pos k) (mul_pos hd' (h.pos i hi))
    · rw [Function.update_of_ne he]
      exact mul_pos hd' (h.pos j hj)
  have h₃ : ∀ j ∈ D, Size μ d (V j) (U j) := by
    intro j hj
    unfold V U
    by_cases he : j = i
    · rw [he, Function.update_self, Function.update_self, tail,
        show 2 * Real.exp (-(k:ℝ)/2) * (d * H i) = 2 * d * H i * Real.exp (-(k:ℝ)/2) by ring]
      exact (h.mom i hi).excess (h.tame i hi) (h.pos i hi) hd hτ
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact (h.mom j hj).size (h.tame j hj) (h.pos j hj).le hd
  have he := mean_prod D hc h₁ h₂ h₃
  have hx (ω) : ∏ j ∈ D, |U j ω| = |F ω| * ∏ j ∈ D.erase i, |G j ω| := by
    rw [← mul_prod_erase _ (fun j => |U j ω|) hi, show U i = F from Function.update_self ..]
    exact congrArg _ (prod_congr rfl fun j hj => by
      rw [show U j = G j from Function.update_of_ne (mem_erase.1 hj).1 ..])
  simp only [hx] at he
  refine he.trans_eq ?_
  rw [← mul_prod_erase _ V hi, ← mul_prod_erase _ (fun j => d * H j) hi, ← mul_assoc]
  unfold V
  rw [Function.update_self]
  exact congrArg _ (prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.1 hj).1 ..)

theorem Regular.change (h : Regular μ G H D) (hd : 2 ≤ d) (hc : #D ≤ d)
    (hτ : (1 + (k:ℝ)) * d * 3 ≤ τ) :
    |moment μ G D - moment μ (bounded τ H G) D| ≤
      (#D:ℝ) * tail k * ∏ j ∈ D, d * H j := by
  have hτ₀ : 0 ≤ τ := le_trans (by positivity) hτ
  have h' := h.cap hτ₀
  have hi (i : ι) (hi : i ∈ D) :
      Integrable (fun ω => |G i ω - bounded τ H G i ω| *
        ∏ j ∈ D.erase i, |G j ω|) μ :=
    (((h.tame i hi).sub (h'.tame i hi)).abs.mul
      (Tame.prod _ fun j hj => (h.tame j (mem_of_mem_erase hj)).abs)).integrable
  rw [moment, moment, ← integral_sub (Tame.prod _ h.tame).integrable (Tame.prod _ h'.tame).integrable]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((Tame.prod _ h.tame).sub (Tame.prod _ h'.tame)).abs.integrable (integrable_finsetSum _ hi)
    (fun ω => Cumulant.abs_prod_sub_le D
      (fun j hj => Cumulant.abs_clip_le (mul_nonneg hτ₀ (h.pos j hj).le) (G j) ω))).trans ?_)
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum fun _ hj => h.excess hd hc hτ hj).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish
end
