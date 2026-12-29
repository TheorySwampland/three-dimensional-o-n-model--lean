module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Terminal.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Common
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The actual magnetic record and the retained finite layers give the
terminal and outside estimates needed for the weighted levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Filter Finset Meet.Weight Real

variable {ι Ω X V R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R] [NormedSpace ℝ R]
  {l : Filter ι} {S : Space Ω V R} {z : ι → V} {A : ι → ℝ} {n : ι → ℕ}
  {layers : ι → ℕ → FormalMultilinearSeries ℝ X V}

def LayerBounds (l : Filter ι) (S : Space Ω V R) (A : ι → ℝ) (n : ι → ℕ)
    (f : ι → ℕ → V) : Prop :=
  ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
    (∀ᶠ s in l, ∀ x, S.size x ≤ A s → ∀ j ∈ Ico (start C (S.size x)) (n s),
      ‖S.read x (f s j - f s (j + 1))‖ ≤ K * exp (-c * j)) ∧
    ∀ ε > (0 : ℝ), ∃ K₀ ≥ (0 : ℝ), ∀ᶠ s in l, ∀ x, S.size x ≤ A s →
      ∀ j ∈ Icc (start C (S.size x)) (n s),
        ‖S.read x (f s j)‖ ≤ K₀ * exp (ε * j - δ * S.size x)

def TerminalError (l : Filter ι) (S : Space Ω V R) (z : ι → V) (A : ι → ℝ) (n : ι → ℕ)
    (layers : ι → ℕ → FormalMultilinearSeries ℝ X V) : Prop :=
  ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ s in l, ∀ x, S.size x ≤ A s →
    ‖S.read x (Path.origin (layers s (n s)) - z s)‖ ≤ K * exp (-c * n s)

private theorem read_zero_norm (x : Ω) (p : Coeff X V 0) :
    ‖(S.degree X 0).read x p‖ = ‖S.read x (p (fun _ => 0))‖ :=
  (ContinuousMultilinearMap.fin0_apply_norm ((S.degree X 0).read x p)
    (x := fun _ => 0)).symm

private theorem weaken {u K K' c c' t : ℝ} (h : u ≤ K * exp (-c * t))
    (hK : 0 ≤ K) (hK' : K ≤ K') (hc : c' ≤ c) (ht : 0 ≤ t) :
    u ≤ K' * exp (-c' * t) :=
  (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) ht)) hK)).trans
      (mul_le_mul_of_nonneg_right hK' (exp_pos _).le)

theorem level_zero (hz : Decay l S z) (ht : TerminalError l S z A n layers)
    (h : LayerBounds l (S.degree X 0) A n (fun s j => layers s j 0)) :
    Level l (S.degree X 0) A n (fun s => raw S z A n layers s 0) (fun s j => layers s j 0) := by
  obtain ⟨cz, hcz, Kz, hKz, hz'⟩ := hz
  obtain ⟨ct, hct, Kt, hKt, ht'⟩ := ht
  obtain ⟨C, hC, c, hc, K, hK, δ, hδ, hstep, hgrowth⟩ := h
  let d := min c (min cz ct)
  let B := max K (max Kz Kt)
  refine ⟨C, hC, d, lt_min hc (lt_min hcz hct), B, hK.trans (le_max_left _ _),
    δ, hδ, ?_, hgrowth⟩
  filter_upwards [hstep, hz', ht'] with s hs hzs hts
  constructor
  · intro x _
    rw [read_zero_norm]
    change ‖S.read x (Path.origin (raw S z A n layers s))‖ ≤ _
    rw [origin_raw]
    exact weaken (hzs x) hKz ((le_max_left _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _)) (S.nonneg x)
  · intro x hx
    rw [read_zero_norm]
    change ‖S.read x (Path.origin (layers s (n s)) - Path.origin (raw S z A n layers s))‖ ≤ _
    rw [origin_raw]
    exact weaken (hts x hx) hKt ((le_max_right _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg _)
  · intro x hx j hj
    exact weaken (hs x hx j hj) hK (le_max_left _ _) (min_le_left _ _) (Nat.cast_nonneg _)

theorem level_pos {i : ℕ} (hi : i ≠ 0)
    (h : LayerBounds l (S.degree X i) A n (fun s j => layers s j i)) :
    Level l (S.degree X i) A n (fun s => raw S z A n layers s i) (fun s j => layers s j i) := by
  obtain ⟨C, hC, c, hc, K, hK, δ, hδ, hstep, hgrowth⟩ := h
  let T := S.degree X i
  have he (s : ι) : raw S z A n layers s i = T.mask (A s) (layers s (n s) i) :=
    raw_pos S z A n layers s hi
  refine ⟨C, hC, c, hc, K, hK, δ, hδ, ?_, hgrowth⟩
  filter_upwards [hstep] with s hs
  constructor
  · intro x hx
    change A s < T.size x at hx
    change ‖T.read x (raw S z A n layers s i)‖ ≤ _
    rw [he s, T.project, ite_eq_right (not_le.mpr hx), norm_zero]
    exact mul_nonneg hK (exp_pos _).le
  · intro x hx
    change T.size x ≤ A s at hx
    change ‖T.read x (layers s (n s) i - raw S z A n layers s i)‖ ≤ _
    rw [he s, map_sub, T.project, ite_eq_left hx, sub_self, norm_zero]
    exact mul_nonneg hK (exp_pos _).le
  · exact hs

theorem level (i : ℕ) (hz : Decay l S z) (ht : TerminalError l S z A n layers)
    (h : LayerBounds l (S.degree X i) A n (fun s j => layers s j i)) :
    Level l (S.degree X i) A n (fun s => raw S z A n layers s i) (fun s j => layers s j i) := by
  by_cases hi : i = 0
  · subst i
    exact level_zero hz ht h
  · exact level_pos hi h

theorem data (hz : Decay l S z) (ht : TerminalError l S z A n layers)
    (h : ∀ i, LayerBounds l (S.degree X i) A n (fun s j => layers s j i))
    (hrough : ∃ C ≥ (1 : ℝ), ∃ H ≥ (0 : ℝ), ∀ i,
      Rough l (S.degree X i) A n (fun s j => layers s j i) C H) :
    Data l S A n (raw S z A n layers) z layers :=
  ⟨hz, fun i => level i hz ht (h i), hrough⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
