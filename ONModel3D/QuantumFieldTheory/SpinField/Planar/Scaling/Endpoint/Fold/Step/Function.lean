module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Continuous

/-! The folded insertion and its two Cartesian derivatives. The multiplier
of the sine pair may vary independently of all cosine labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type}

abbrev Triple (I : Type) := (I → Circle) × (I → ℝ) × (I → ℝ)

def pair [DecidableEq I] (a : I) (x : I → ℝ) (i j : I) : ℝ :=
  (Pi.single a 1 : I → ℝ) i * x j + (Pi.single a 1 : I → ℝ) j * x i

def ds [DecidableEq I] (a : I) (u : I → Circle) (y : I → ℝ) (i j : I) : ℝ :=
  2 * re (u i / u j) * pair a y i j

variable [Fintype E] (g : Graph I E)

def drift [DecidableEq I] (a : I) (u : I → Circle) (x : I → ℝ) : ℝ :=
  ∑ e, 2 * g.coupling e * re (u (g.left e) / u (g.right e)) *
    pair a x (g.left e) (g.right e)

variable (c : ℝ) (P : Pay I) (p : XY.Charge I) (l : List I)

def insert (u : I → Circle) (x y : I → ℝ) : ℝ :=
  re (p u) * word x l * cost g c P u x y

def dx [DecidableEq I] (a : I) (u : I → Circle) (x y : I → ℝ) : ℝ :=
  (l.count a : ℝ) * insert g c P p (l.erase a) u x y +
    insert g c P p l u x y * drift g a u x

def dy [DecidableEq I] (a : I) (u : I → Circle) (x y : I → ℝ) : ℝ :=
  re (p u) * word x l * P (ds a u y) * Real.exp (energy g u x y) +
    insert g c P p l u x y * drift g a u y

attribute [local fun_prop] XY.continuous_re XY.continuous_im

theorem cost_cont :
    Continuous (fun b : Triple I => cost g c P b.1 b.2.1 b.2.2) := by
  unfold cost signal energy
  fun_prop

theorem insert_cont :
    Continuous (fun b : Triple I => insert g c P p l b.1 b.2.1 b.2.2) :=
  ((continuous_re.comp ((map_continuous p).comp continuous_fst)).mul
    ((continuous_word l).comp continuous_snd.fst)).mul (cost_cont g c P)

theorem dx_cont [DecidableEq I] (a : I) :
    Continuous (fun b : Triple I => dx g c P p l a b.1 b.2.1 b.2.2) := by
  refine (continuous_const.mul (insert_cont g c P p (l.erase a))).add
    ((insert_cont g c P p l).mul ?_)
  unfold drift pair
  fun_prop

theorem dy_cont [DecidableEq I] (a : I) :
    Continuous (fun b : Triple I => dy g c P p l a b.1 b.2.1 b.2.2) := by
  refine Continuous.add ?_ ((insert_cont g c P p l).mul ?_)
  · refine (((continuous_re.comp ((map_continuous p).comp continuous_fst)).mul
      ((continuous_word l).comp continuous_snd.fst)).mul (P.continuous.comp ?_)).mul ?_
    · unfold ds pair
      fun_prop
    · unfold energy
      fun_prop
  · unfold drift pair
    fun_prop

variable [Fintype I]

theorem integrable_insert (r : I → ℝ) :
    Integrable (fun z : Sample I => insert g c P p l z.1 (first r z) (second r z)) (law I) :=
  ((insert_cont g c P p l).comp (continuous_fst.prodMk
    ((continuous_first r).prodMk (continuous_second r)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

private theorem re_bound (z : Circle) : |re z| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

omit [Fintype I] in
private theorem word_bound (r : I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (z : Sample I) :
    |word (first r z) l| ≤ 1 := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have ha : |first r z a| ≤ 1 := by
      rw [first,abs_mul,abs_of_nonneg (h₀ a)]
      exact (mul_le_of_le_one_right (h₀ a) (re_bound _)).trans (h₁ a)
    change |first r z a * word (first r z) l| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans ha

/-- The bound does not depend on the center charge or the number of
undisclosed labels, since all radii lie in the closed unit interval. -/
theorem read_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (r : I → ℝ), 0 ≤ r → r ≤ 1 →
    ∀ (p : XY.Charge I) (l : List I), -M ≤ read g c P r p l := by
  let K : Set ((I → ℝ) × Sample I) := Set.Icc 0 1 ×ˢ Set.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hh : Continuous (fun z : (I → ℝ) × Sample I =>
      (z.2.1,first z.1 z.2,second z.1 z.2)) := by
    unfold first second
    fun_prop
  have hc := (cost_cont g c P).comp hh
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc.abs.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun r h₀ h₁ p l => ?_⟩
  refine (abs_le.mp ?_).1
  unfold read
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := max M 0) ?_).trans_eq (by simp)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  have hmem : (r,z) ∈ K := ⟨⟨h₀,h₁⟩,Set.mem_univ _⟩
  have hle := hM (Set.mem_image_of_mem _ hmem)
  simp only [Function.comp_apply] at hle
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hle.trans (le_max_left _ _))
  exact (mul_le_of_le_one_right (abs_nonneg _) (word_bound l r h₀ h₁ z)).trans (re_bound _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step
end
