module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Side

/-!
# The Ward identity of the limiting functional on a large box

The lattice identity is divided by the square of the resolution. Each face
contributes its area times the bound of the functional there. The error of
the bounds is removed last, with the box fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement.Fold (M)
open Scaling.Collision (cell)
open Functional (mirror spinAt bondAt)
open Overlap (head)
open Finset (Icc)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ} {p : Point 2} {H : ℝ} {N : ℕ}

/-- The bound with an error δ on every face. -/
theorem box_error (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hm : Moves ν z a b r h) (hp : 0 < p 0) (hH : 2 * p 0 ≤ H) (h₁ : 2 * |p 1| ≤ H)
    (h₂ : 2 * |p 2| ≤ H) {m : ℕ → ℝ} {B : ℝ}
    (hnear : ∀ s t, functional ν z a b r h (bondAt 0 ![0, s, t] + double p) = 0)
    (hfar : ∀ i ≤ N, ∀ s t, |s| ≤ 2 ^ i * H → |t| ≤ 2 ^ i * H →
      (i = 0 ∨ 2 ^ i * H ≤ 2 * max |s| |t|) →
        |functional ν z a b r h (bondAt 0 ![H, s, t] + double p)| ≤ m i)
    (hside : ∀ s t q, 0 ≤ s → s ≤ H → |t| ≤ 2 ^ N * H → |q| = 2 ^ N * H →
      |functional ν z a b r h (bondAt 1 ![s, q, t] + double p)| ≤ B ∧
        |functional ν z a b r h (bondAt 2 ![s, t, q] + double p)| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    |functional ν z a b r h (spinAt 0 (mirror p) + spinAt 1 p)| ≤
      ∑ k ∈ Finset.range (N + 1), 9 * (2 ^ k * H) ^ 2 * (m k + δ) +
        9 * (2 ^ N * H) ^ 2 * δ + 24 * (H * (2 ^ N * H)) * (B + δ) := by
  have hH₀ : 0 < H := by linarith
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono he.large tendsto_id
  have hA₀ : 0 < 2 ^ N * H := by positivity
  have hm₀ (k : ℕ) (hk : k ≤ N) : 0 ≤ m k := by
    have h2 : 0 ≤ 2 ^ k * H := by positivity
    refine (abs_nonneg _).trans (hfar k hk (2 ^ k * H) 0 (abs_of_nonneg h2).le
      (by rw [abs_zero]; exact h2) (.inr ?_))
    rw [abs_of_nonneg h2]
    linarith [le_max_left (2 ^ k * H) |(0 : ℝ)|]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hside 0 0 (2 ^ N * H) le_rfl hH₀.le
    (by rw [abs_zero]; exact hA₀.le) (abs_of_pos hA₀)).1
  have hup := side_faces (N := N) hm hr hp hH h₁ h₂ hside
    (c := fun j => ((⌊2 ^ N * H * r j⌋₊ : ℕ) : ℤ))
    ((floor_tendsto hr hA₀.le).congr fun j => by rw [Int.cast_natCast]) (abs_of_pos hA₀) hδ
  have hdown := side_faces (N := N) hm hr hp hH h₁ h₂ hside
    (floor_succ_tendsto hr hA₀.le) (by rw [abs_neg, abs_of_pos hA₀]) hδ
  refine le_of_tendsto (varied_tendsto hm hr hp).abs ?_
  filter_upwards [hyper_le (box_ready he hp hH h₁ h₂ N),
    normal_faces hm hr hp hH hnear hfar hδ, hup, hdown] with j k₀ k₁ k₂ k₃
  obtain ⟨hrj, hX, hL, ha₁, ha₂, hoff⟩ := k₀
  have hr' : (0 : ℝ) < r j := by exact_mod_cast hrj
  let x := cell (mesh (r j)) p
  let V (i : Fin 3) (s t u : ℤ) := face ν z a b r h x (M x) j i (site (s, t, u))
  have hw := ratio_ward (z := z) hν hrj hL (far_continuous ν a b (r j) (h j)) ha₁ ha₂ hoff
  have hLX : ((⌊H * r j⌋₊ : ℕ) : ℝ) ≤ H * r j := Nat.floor_le (by positivity)
  have hlA : ((⌊2 ^ N * H * r j⌋₊ : ℕ) : ℝ) ≤ 2 ^ N * H * r j := Nat.floor_le (by positivity)
  have hlA' : ((⌊2 ^ N * H * r j⌋₊ : ℕ) : ℝ) ≤ 2 ^ N * (H * r j) := by rwa [← mul_assoc]
  have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
  have hA₁ : 1 ≤ 2 ^ N * H * r j := by
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h2 hX
  have hin {t : ℤ} (ht : t ∈ Icc (-((⌊2 ^ N * H * r j⌋₊ : ℕ) : ℤ)) ⌊2 ^ N * H * r j⌋₊) :
      |(t : ℝ)| ≤ 2 ^ N * H * r j := (mem_abs ht).trans hlA
  have hsin {s : ℤ} (hs : s ∈ Icc (0 : ℤ) ⌊H * r j⌋₊) : 0 ≤ s ∧ (s : ℝ) ≤ H * r j := by
    obtain ⟨s₁, s₂⟩ := Finset.mem_Icc.mp hs
    exact ⟨s₁, le_trans (by exact_mod_cast s₂) hLX⟩
  have s₀ := shell_sum hX hlA' (f := fun t u => |V 0 ⌊H * r j⌋₊ t u|) (c := fun k => m k + δ)
    (fun k hk => by linarith [hm₀ k hk]) fun k hk t _ u _ hs => k₁.1 k hk t u hs
  have s₁ := flat_sum hA₁ hlA hδ.le (f := fun t u => |V 0 0 t u|) fun t ht u hu =>
    (k₁.2 t u (hin ht) (hin hu)).trans_eq (zero_add δ)
  have hBδ : 0 ≤ B + δ := by linarith
  have s₂ := side_sum hX hA₁ hLX hlA hBδ (f := fun s u => |V 1 s ⌊2 ^ N * H * r j⌋₊ u|)
    fun s hs u hu => (k₂ s u (hsin hs).1 (hsin hs).2 (hin hu)).1
  have s₃ := side_sum hX hA₁ hLX hlA hBδ
    (f := fun s u => |V 1 s (-((⌊2 ^ N * H * r j⌋₊ : ℕ) : ℤ) - 1) u|)
    fun s hs u hu => (k₃ s u (hsin hs).1 (hsin hs).2 (hin hu)).1
  have s₄ := side_sum hX hA₁ hLX hlA hBδ (f := fun s t => |V 2 s t ⌊2 ^ N * H * r j⌋₊|)
    fun s hs u hu => (k₂ s u (hsin hs).1 (hsin hs).2 (hin hu)).2
  have s₅ := side_sum hX hA₁ hLX hlA hBδ
    (f := fun s t => |V 2 s t (-((⌊2 ^ N * H * r j⌋₊ : ℕ) : ℤ) - 1)|)
    fun s hs u hu => (k₃ s u (hsin hs).1 (hsin hs).2 (hin hu)).2
  have hab := (congrArg abs hw).le.trans (faces_abs V)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (r j : ℝ) ^ 2)] at hab
  have hshells : ∑ k ∈ Finset.range (N + 1), 9 * (2 ^ k * (H * r j)) ^ 2 * (m k + δ) =
      (r j : ℝ) ^ 2 * ∑ k ∈ Finset.range (N + 1), 9 * (2 ^ k * H) ^ 2 * (m k + δ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hshells] at s₀
  refine le_of_mul_le_mul_left (hab.trans ?_) (by positivity : (0 : ℝ) < (r j : ℝ) ^ 2)
  refine (add_le_add (add_le_add (add_le_add s₀ s₁) (add_le_add s₂ s₃))
    (add_le_add s₄ s₅)).trans_eq ?_
  ring

/-- The Ward identity on a large box, with one absolute constant. -/
theorem ward (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hm : Moves ν z a b r h) (hp : 0 < p 0) (hH : 2 * p 0 ≤ H) (h₁ : 2 * |p 1| ≤ H)
    (h₂ : 2 * |p 2| ≤ H) {m : ℕ → ℝ} {B : ℝ}
    (hnear : ∀ s t, functional ν z a b r h (bondAt 0 ![0, s, t] + double p) = 0)
    (hfar : ∀ i ≤ N, ∀ s t, |s| ≤ 2 ^ i * H → |t| ≤ 2 ^ i * H →
      (i = 0 ∨ 2 ^ i * H ≤ 2 * max |s| |t|) →
        |functional ν z a b r h (bondAt 0 ![H, s, t] + double p)| ≤ m i)
    (hside : ∀ s t q, 0 ≤ s → s ≤ H → |t| ≤ 2 ^ N * H → |q| = 2 ^ N * H →
      |functional ν z a b r h (bondAt 1 ![s, q, t] + double p)| ≤ B ∧
        |functional ν z a b r h (bondAt 2 ![s, t, q] + double p)| ≤ B) :
    |functional ν z a b r h (spinAt 0 (mirror p) + spinAt 1 p)| ≤
      24 * (∑ i ∈ Finset.range (N + 1), (2 ^ i * H) ^ 2 * m i + 2 ^ N * H ^ 2 * B) := by
  let G (δ : ℝ) : ℝ := ∑ k ∈ Finset.range (N + 1), 9 * (2 ^ k * H) ^ 2 * (m k + δ) +
    9 * (2 ^ N * H) ^ 2 * δ + 24 * (H * (2 ^ N * H)) * (B + δ)
  have hG : Continuous G := by
    unfold G
    fun_prop
  have hl : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := (hG.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun δ hδ =>
    box_error he hν hm hp hH h₁ h₂ hnear hfar hside hδ)).trans ?_
  have hm₀ (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
      9 * (2 ^ k * H) ^ 2 * (m k + 0) ≤ 24 * ((2 ^ k * H) ^ 2 * m k) := by
    have h2 : 0 ≤ 2 ^ k * H := by
      have : 0 < H := by linarith
      positivity
    have hmk : 0 ≤ m k := by
      refine (abs_nonneg _).trans (hfar k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        (2 ^ k * H) 0 (abs_of_nonneg h2).le (by rw [abs_zero]; exact h2) (.inr ?_))
      rw [abs_of_nonneg h2]
      linarith [le_max_left (2 ^ k * H) |(0 : ℝ)|]
    have := mul_nonneg (sq_nonneg (2 ^ k * H)) hmk
    linarith
  have hs := Finset.sum_le_sum hm₀
  rw [← Finset.mul_sum] at hs
  unfold G
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
