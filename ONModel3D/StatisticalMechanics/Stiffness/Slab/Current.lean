module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Wave
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Floor
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Tail

/-! Contacts and currents of the time edges of a periodic prism in a field. Their
means depend on the difference of the positions only, and the mean product of
two currents is bounded by the transverse kernel at the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (prismMap uniform contact wedge curvature)
open QuantumFieldTheory.SpinField.Critical.Activation

variable {N : ℕ+} {i j : Fin N} {β h : ℝ} {L M : ℕ} [NeZero L] [NeZero M]


/-- The action of the prism in the field. -/
abbrev prismAct (i : Fin N) (β h : ℝ) (L M : ℕ) [NeZero L] [NeZero M] :
    (ZMod L × Plate M → Spin N) → ℝ :=
  act i Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) (fun _ => h)

/-- The next site in time. -/
def later (x : ZMod L × Plate M) : ZMod L × Plate M := (x.1 + 1, x.2)

omit [NeZero L] [NeZero M] in
theorem later_eq (x : ZMod L × Plate M) : later x = x + (1, 0) := by simp [later, Prod.ext_iff]

/-- Translations keep the means in the field. -/
theorem mean_translate (a : ZMod L × Plate M) {F : (ZMod L × Plate M → Spin N) → ℝ}
    (hF : Continuous F) :
    mean (prismAct i β h L M) (fun σ => F fun x => σ (a + x)) = mean (prismAct i β h L M) F := by
  have he (F : (ZMod L × Plate M → Spin N) → ℝ) : mean (prismAct i β h L M) F =
      ∫ η, F η ∂(fieldLaw β (prismMap L M) i h).toMeasure := by
    rw [← Twist.mean_field]
    refine congrArg (mean · _) (funext fun σ => ?_)
    rw [show FixedCenter.Large.action (N := N) β (prismMap L M) = LayerBridge.Capacity.exchange
      Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) from
        FixedCenter.Large.Plane.action_eq β _]
    simp only [act, projection, total, Finset.mul_sum]
  rw [he, he]
  have hs := stationary_fieldLaw (N := N) β (prismMap L M) i h a
  have h1 := integral_map (μ := (fieldLaw β (prismMap L M) i h).toMeasure) hs.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hs.map_eq] at h1
  exact h1.symm

omit [NeZero L] [NeZero M] in
theorem continuous_wedge_at (x y : ZMod L × Plate M) :
    Continuous fun σ : ZMod L × Plate M → Spin N => wedge i j (σ x) (σ y) :=
  ((ExternalField.Decay.continuous_coord x i).mul (ExternalField.Decay.continuous_coord y j)).sub
    ((ExternalField.Decay.continuous_coord x j).mul (ExternalField.Decay.continuous_coord y i))

omit [NeZero L] [NeZero M] in
theorem continuous_contact_at (x y : ZMod L × Plate M) :
    Continuous fun σ : ZMod L × Plate M → Spin N => contact i j (σ x) (σ y) :=
  ((ExternalField.Decay.continuous_coord x i).mul (ExternalField.Decay.continuous_coord y i)).add
    ((ExternalField.Decay.continuous_coord x j).mul (ExternalField.Decay.continuous_coord y j))

/-- The mean contact of a time edge. -/
def contactMean (i j : Fin N) (β h : ℝ) (L M : ℕ) [NeZero L] [NeZero M] : ℝ :=
  mean (prismAct i β h L M) fun σ => contact i j (σ 0) (σ (later 0))

/-- The mean product of the currents of two time edges. -/
def currentMean (i j : Fin N) (β h : ℝ) (L M : ℕ) [NeZero L] [NeZero M] (z : ZMod L × Plate M) : ℝ :=
  mean (prismAct i β h L M) fun σ =>
    wedge i j (σ 0) (σ (later 0)) * wedge i j (σ z) (σ (later z))

theorem mean_contact_later (x : ZMod L × Plate M) :
    mean (prismAct i β h L M) (fun σ => contact i j (σ x) (σ (later x))) =
      contactMean i j β h L M := by
  have h1 := mean_translate (N := N) (i := i) (β := β) (h := h) x
    (continuous_contact_at (i := i) (j := j) (0 : ZMod L × Plate M) (later 0))
  rw [contactMean, ← h1]
  refine congrArg (mean _) (funext fun σ => ?_)
  change _ = contact i j (σ (x + 0)) (σ (x + later 0))
  rw [add_zero, later_eq, later_eq, zero_add]

theorem mean_current_later (x y : ZMod L × Plate M) :
    mean (prismAct i β h L M) (fun σ => wedge i j (σ x) (σ (later x)) * wedge i j (σ y) (σ (later y))) =
      currentMean i j β h L M (y - x) := by
  have h1 := mean_translate (N := N) (i := i) (β := β) (h := h) x
    ((continuous_wedge_at (i := i) (j := j) (0 : ZMod L × Plate M) (later 0)).mul
      (continuous_wedge_at (i := i) (j := j) (y-x) (later (y-x))))
  refine Eq.trans (congrArg (mean _) (funext fun σ => ?_)) h1
  change _ = wedge i j (σ (x + 0)) (σ (x + later 0)) *
    wedge i j (σ (x + (y - x))) (σ (x + later (y - x)))
  rw [add_zero, later_eq, later_eq, later_eq, later_eq, zero_add, add_sub_cancel,
    show x + (y - x + (1,0)) = y + (1,0) by abel]

/-- Two bounded axial coordinates do not enlarge the transverse two-point function. -/
theorem abs_fourth_le (hij : i ≠ j) (hβ : 0 ≤ β) (a b x y : ZMod L × Plate M) :
    |mean (prismAct i β h L M) (fun σ => (σ a).val i * (σ b).val i * ((σ x).val j * (σ y).val j))| ≤
      kernel (N := N) i j Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β)
        (fun _ => h) x y := by
  classical
  have cc (x : ZMod L × Plate M) (c : Fin N) := ExternalField.Decay.continuous_coord (N := N) x c
  have hH := continuous_act (N := N) i Prod.fst (FixedCenter.Large.target (prismMap L M))
    (fun _ => β) fun _ => h
  have hs (s : ℝ) (hs : |s| = 1) : 0 ≤ mean (prismAct i β h L M)
      (fun σ => (1 + s * ((σ a).val i * (σ b).val i)) * ((σ x).val j * (σ y).val j)) := by
    rw [prismAct, act_eq]
    refine ExternalField.Decay.mean_pair_nonneg (fun _ => hβ) (profile_free hij) (fun _ => rfl) x y
      (φ := fun σ => 1 + s * ((σ a).val i * (σ b).val i))
      (continuous_const.add (continuous_const.mul ((cc a i).mul (cc b i)))) (fun ε σ => ?_) fun σ => ?_
    · have h1 (z : ZMod L × Plate M) : (FixedCenter.Large.Sign.flip j ε σ z).val i = (σ z).val i :=
        FixedCenter.Large.Sign.flip_other ε σ z hij
      simp only [h1]
    · have h1 := ExternalField.Decay.abs_coord_le a i σ
      have h2 := ExternalField.Decay.abs_coord_le b i σ
      have h3 : |s * ((σ a).val i * (σ b).val i)| ≤ 1 := by
        rw [abs_mul, hs, one_mul, abs_mul]
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith only [(abs_le.mp h3).1]
  have hexp (s : ℝ) : mean (prismAct i β h L M)
      (fun σ => (1 + s * ((σ a).val i * (σ b).val i)) * ((σ x).val j * (σ y).val j)) =
        kernel (N := N) i j Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β)
          (fun _ => h) x y + s * mean (prismAct i β h L M)
            (fun σ => (σ a).val i * (σ b).val i * ((σ x).val j * (σ y).val j)) := by
    have h1 := LayerBridge.Capacity.mean_add _ ((cc x j).mul (cc y j))
      ((((cc a i).mul (cc b i)).mul ((cc x j).mul (cc y j))).const_mul s) hH
    have h2 := LayerBridge.Capacity.mean_const_mul (prismAct i β h L M)
      (fun σ => (σ a).val i * (σ b).val i * ((σ x).val j * (σ y).val j)) s
    refine Eq.trans (congrArg (mean _) (funext fun σ => ?_)) (h1.trans (congrArg _ h2))
    simp only [Pi.mul_apply]
    ring
  have h1 := hs 1 (by norm_num)
  have h2 := hs (-1) (by norm_num)
  rw [hexp] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-- The mean product of two currents against the kernel at the four pairs of endpoints. -/
theorem abs_currentMean_le (hij : i ≠ j) (hβ : 0 ≤ β) (z : ZMod L × Plate M) :
    |currentMean (N := N) i j β h L M z| ≤ 2 * torusKernel (N := N) i j β h (prismMap L M) z +
      torusKernel (N := N) i j β h (prismMap L M) (z + (1,0)) +
        torusKernel (N := N) i j β h (prismMap L M) (z - (1,0)) := by
  have cc (x : ZMod L × Plate M) (c : Fin N) := ExternalField.Decay.continuous_coord (N := N) x c
  have hH := continuous_act (N := N) i Prod.fst (FixedCenter.Large.target (prismMap L M))
    (fun _ => β) fun _ => h
  let F (a b x y : ZMod L × Plate M) (σ : ZMod L × Plate M → Spin N) : ℝ :=
    (σ a).val i * (σ b).val i * ((σ x).val j * (σ y).val j)
  have hF (a b x y : ZMod L × Plate M) : Continuous (F a b x y) :=
    ((cc a i).mul (cc b i)).mul ((cc x j).mul (cc y j))
  let o := later (0 : ZMod L × Plate M)
  let z' := later z
  have he : currentMean (N := N) i j β h L M z = mean (prismAct i β h L M) (F 0 z o z') -
      mean (prismAct i β h L M) (F 0 z' o z) - (mean (prismAct i β h L M) (F o z 0 z') -
        mean (prismAct i β h L M) (F o z' 0 z)) := by
    have s1 := LayerBridge.Capacity.mean_sub _ (hF 0 z o z') (hF 0 z' o z) hH
    have s2 := LayerBridge.Capacity.mean_sub _ (hF o z 0 z') (hF o z' 0 z) hH
    have s3 := LayerBridge.Capacity.mean_sub (prismAct i β h L M)
      (F := fun σ => F 0 z o z' σ - F 0 z' o z σ) (G := fun σ => F o z 0 z' σ - F o z' 0 z σ)
      ((hF 0 z o z').sub (hF 0 z' o z)) ((hF o z 0 z').sub (hF o z' 0 z)) hH
    refine Eq.trans (congrArg (mean _) (funext fun σ => ?_))
      (s3.trans (congrArg₂ (· - ·) s1 s2))
    simp only [wedge, F]
    ring
  have b1 := abs_fourth_le (N := N) (h := h) hij hβ 0 z o z'
  have b2 := abs_fourth_le (N := N) (h := h) hij hβ 0 z' o z
  have b3 := abs_fourth_le (N := N) (h := h) hij hβ o z 0 z'
  have b4 := abs_fourth_le (N := N) (h := h) hij hβ o z' 0 z
  rw [kernel_shift] at b1 b2 b3 b4
  have e1 : z' - o = z := by simp only [z', o, later_eq]; abel
  have e2 : z - o = z - (1,0) := by simp only [o, later_eq, zero_add]
  have e3 : z' - 0 = z + (1,0) := by simp only [z', later_eq, sub_zero]
  rw [e1] at b1
  rw [e2] at b2
  rw [e3] at b3
  rw [sub_zero] at b4
  rw [he, abs_le]
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have a3 := abs_le.mp b3
  have a4 := abs_le.mp b4
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
