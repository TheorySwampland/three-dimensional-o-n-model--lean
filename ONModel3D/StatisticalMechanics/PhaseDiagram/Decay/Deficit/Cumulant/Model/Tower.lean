module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Mean

/-! The data of the merging for the amplitudes of a state: the layers `M ^ j`, the smoothing
weights of order `K`, and the update of a label which is separated from its block in one of the
nine lattice directions. Section 一 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Source (Steep)

variable {N : ℕ+} {ι : Type}

/-- The numbers of the merging: the labels `d`, the order `K`, the ratio `M` and the number `J` of
the layers, the scale `L`, the size `β` of a reading there, the exponents `ρ` and `ε`, and the
norm `Λ` of the averages. -/
structure Param where
  d : ℕ
  K : ℕ
  M : ℕ
  J : ℕ
  L : ℝ
  β : ℝ
  ρ : ℝ
  ε : ℝ
  Λ : ℝ

namespace Param

variable (P : Param)

/-- The ratio of the scale and a layer, at least one. -/
def ratio (j : ℕ) : ℝ := max 1 (P.L / P.M ^ j)

/-- The size of a reading averaged in a layer. -/
def size (j : ℕ) : ℝ := P.β * (P.L / P.M ^ j) ^ P.ρ

/-- The cut-off in units of the size. -/
def cut (j : ℕ) : ℝ := P.M * P.ratio j ^ P.ε

/-- The distance of a separated label. -/
def gap (j : ℕ) : ℝ := P.M ^ 10 * P.M ^ j * P.ratio j ^ P.ε

/-- The gain of the average of a separated label. -/
def gain (j : ℕ) : ℝ := (1 + P.Λ) * (4 * Source.gain / (P.M ^ 10 * P.ratio j ^ P.ε)) ^ P.K

/-- The conditions on the numbers. -/
structure Fits : Prop where
  d : 1 ≤ P.d
  K : 1 ≤ P.K
  three : 3 ≤ P.M
  order : 2 * P.K ^ 2 ≤ P.M
  label : 24 * P.d ≤ P.M
  L : 0 < P.L
  β : 0 < P.β
  ρ : 0 ≤ P.ρ
  ε : 0 ≤ P.ε
  one : 1 ≤ P.Λ
  norm : 8 * (P.K:ℝ) ^ 3 ≤ P.Λ
  gain : (1 + P.Λ) * (4 * Source.gain / P.M ^ 10) ^ P.K ≤ 1

variable {P}

theorem one_ratio (P : Param) (j : ℕ) : 1 ≤ P.ratio j := le_max_left _ _

theorem Fits.power (h : P.Fits) (j : ℕ) : 1 ≤ P.ratio j ^ P.ε :=
  Real.one_le_rpow (P.one_ratio j) h.ε

theorem Fits.M_pos (h : P.Fits) : (0:ℝ) < P.M := by exact_mod_cast (by have := h.three; omega : 0 < P.M)

theorem Fits.gain_pos (h : P.Fits) (j : ℕ) : 0 < P.gain j := by
  have h1 := h.power j
  have h2 := h.M_pos
  have h3 := h.one
  have h4 : 0 < Source.gain := by norm_num [Source.gain]
  unfold Param.gain; positivity

theorem Fits.gain_le (h : P.Fits) (j : ℕ) : P.gain j ≤ 1 := by
  have h1 := h.power j
  have h2 := h.M_pos
  have h3 := h.one
  have h4 : 0 < Source.gain := by norm_num [Source.gain]
  refine le_trans ?_ h.gain
  unfold Param.gain
  gcongr
  exact le_mul_of_one_le_right (by positivity) h1

theorem Fits.size_pos (h : P.Fits) (j : ℕ) : 0 < P.size j :=
  mul_pos h.β (Real.rpow_pos_of_pos (div_pos h.L (pow_pos h.M_pos j)) _)

theorem Fits.size_anti (h : P.Fits) : Antitone P.size := fun a b hab => by
  have h2 := h.M_pos
  have h3 : (1:ℝ) ≤ P.M := by exact_mod_cast (by have := h.three; omega : 1 ≤ P.M)
  have h4 := h.L
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ h.ρ) h.β.le
  exact div_le_div_of_nonneg_left h4.le (by positivity) (pow_le_pow_right₀ h3 hab)

theorem Fits.cut_ge (h : P.Fits) (j : ℕ) : (P.M:ℝ) ≤ P.cut j :=
  le_mul_of_one_le_right h.M_pos.le (h.power j)

end Param

/-- The nine lattice directions. -/
def IsFace (n : Normal) : Prop :=
  (∃ k, n = .axis k) ∨ ∃ k i h s hs, n = .diag k i h s hs

theorem IsFace.steep {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hr : IsReflectionPositiveState ν.toMeasure) {n : Normal} (h : IsFace n) : Steep ν n := by
  rcases h with ⟨k, rfl⟩ | ⟨k, i, h, s, hs, rfl⟩
  · exact Source.steep_axis hr k
  · exact Source.steep_diag hr h hs

/-- The label `i` is separated in one direction by the distance `g` from the other labels of the
block, and all sites `E` of the fixed insertion lie on one side of it. -/
def Apart (x : ι → Site) (E : Set Site) (g : ℝ) (C : Finset (Option ι)) (i : ι) : Prop :=
  ∃ n, IsFace n ∧ (∀ k, k ≠ i → some k ∈ C → g ≤ |((n.ht (x i) - n.ht (x k) : ℤ) : ℝ)|) ∧
    (none ∈ C → (∀ y ∈ E, (n.ht y : ℝ) + g ≤ n.ht (x i)) ∨ ∀ y ∈ E, (n.ht (x i) : ℝ) + g ≤ n.ht y)

/-- The frame of the merging with all pairs. -/
def frame (P : Param) (x : ι → Site) (E : Set Site) : Frame ι where
  point := x
  rel _ _ := True
  near j := P.M ^ j
  free j := Apart x E (P.gap j)

open scoped Classical in
/-- The average of a layer, the point mass before the first layer. -/
def kernel (K M r : ℕ) : Site →₀ ℝ :=
  if h : 1 ≤ K ∧ 2 * K ^ 2 ≤ M ^ r ∧ 1 ≤ r then (exists_smooth_kernel h.1 h.2.1).choose else .single 0 1

theorem kernel_properties {K M r : ℕ} (hK : 1 ≤ K) (h : 2 * K ^ 2 ≤ M) (hr : 1 ≤ r) :
    IsKernel K (M ^ r) (kernel K M r) ∧ Table.Smooth.IsSmoothing K (M ^ r) (kernel K M r) := by
  have h1 : 1 ≤ K ∧ 2 * K ^ 2 ≤ M ^ r ∧ 1 ≤ r := ⟨hK, h.trans (Nat.le_self_pow (by omega) M), hr⟩
  rw [kernel, dite_eq_left h1]
  exact (exists_smooth_kernel h1.1 h1.2.1).choose_spec

theorem kernel_spec {K M r : ℕ} (hK : 1 ≤ K) (h : 2 * K ^ 2 ≤ M) (hr : 1 ≤ r) :
    IsKernel K (M ^ r) (kernel K M r) :=
  (kernel_properties hK h hr).1

theorem kernel_zero (K M : ℕ) : kernel K M 0 = .single 0 1 := dite_eq_right (by omega)

/-- The data of the merging for a state and an insertion `Z` at the sites `E`. -/
def tower (P : Param) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (h : ∀ z, MeasurePreserving (move z) ν.toMeasure ν.toMeasure) (x : ι → Site) (E : Set Site)
    (Z : SpinConfiguration N → ℝ) : Tower ι (SpinConfiguration N) ν.toMeasure where
  frame := frame P x E
  model := calculus i j ν h
  extra := Z
  extraField := sites E
  label := P.d
  last := P.J
  norm := P.Λ
  kernel := kernel P.K P.M
  radius j := P.M ^ j
  size := P.size
  cut := P.cut
  deep j := ⌊P.cut j / (6 * P.d)⌋₊ - 1
  gain := P.gain

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
