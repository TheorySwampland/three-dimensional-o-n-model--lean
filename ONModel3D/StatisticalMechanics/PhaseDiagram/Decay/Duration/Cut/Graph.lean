module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Rotation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Mean

/-! The alternating cut bound on a finite ferromagnetic graph, summable/duration.md (3).
The traceless second moment in a transverse colour is the mean time of the arms, by the
rotation symmetry of the remaining model at every residual radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory Set
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.Critical.Charge
open MvPolynomial (X)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {N : ℕ+} {i j : Fin N} {F H : Reading I} {q : I → ℝ}

omit [DecidableEq I] in
/-- The labels of `k` arms from `o` to the window `W`. -/
def arms (W : I → ℝ≥0) (o : I) (k : ℕ) : Poly I := X (Sum.inl o) ^ k * outer W ^ k

theorem cuts_mono (a : I → ℝ≥0) (h : I → ℝ) (n : ℕ) (f : I → ℝ) (hq : 0 ≤ q)
    (hm : ∀ s, 0 ≤ s → s ≤ q → F s ≤ H s) : cuts g a h F n f q ≤ cuts g a h H n f q := by
  induction n generalizing f q with
  | zero => exact Marks.below _ hq hm
  | succ n ih =>
    exact Finset.sum_le_sum fun x _ => mul_le_mul_right
      (Marks.below _ hq fun s hs hr => ih _ hs fun t ht hl => hm t ht (hl.trans hr)) _

variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure (I → V)) [SFinite μ] {φ : (I → V) → ℝ≥0∞}

theorem iterate_blend (b : Kernel I) (n : ℕ) (hφ : Measurable φ) (hF : Measurable F) :
    iterate b n (blend μ φ F) = blend μ φ (iterate b n F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, ih, act_blend μ b hφ (measurable_iterate b hF n)]; rfl

theorem cuts_blend (a : I → ℝ≥0) (h : I → ℝ) (n : ℕ) (f : I → ℝ) (hφ : Measurable φ)
    (hF : Measurable F) : cuts g a h (blend μ φ F) n f = blend μ φ (cuts g a h F n f) := by
  induction n generalizing f with
  | zero => exact act_blend μ _ hφ hF
  | succ n ih =>
    funext q
    have hm (x : I) := measurable_cuts g a h hF n (Pi.single x 1)
    have hs : cuts g a h F (n + 1) f = fun q => ∑' x, (a x : ℝ≥0∞) *
        act (mix g (Pi.single x 1) f) (cuts g a h F n (Pi.single x 1)) q := by
      funext q
      rw [tsum_fintype]
      rfl
    rw [hs, blend_tsum μ hφ fun x => (measurable_act _ (hm x)).const_mul _, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [blend_scale μ hφ (measurable_act _ (hm x)), ih, act_blend μ _ hφ (hm x)]

omit [DecidableEq I] in
/-- Lebesgue measure on the transverse configurations. -/
def flat (I : Type) [Fintype I] (i j : Fin N) : Measure (I → Transverse i j) := volume

omit [DecidableEq I] in
instance (i j : Fin N) : SFinite (flat I i j) :=
  inferInstanceAs (SFinite (Measure.pi fun _ : I => (volume : Measure (Transverse i j))))

omit [DecidableEq I] in
theorem moment_flat (h : i ≠ j) {G : (I → Transverse i j) → ℝ} (hG : Continuous G) (h₀ : 0 ≤ G)
    (f : Poly I) : ENNReal.ofReal (moment g h G f) =
      scale i j ^ Fintype.card I * blend (flat I i j) (tilt g G) (value g f) 1 :=
  moment_blend g h hG h₀ f

variable (W a : I → ℝ≥0) (o : I) (K : ℕ)

/-- The remaining `K` arms and the vacuum, at given total squared radii. -/
def remain (i j : Fin N) : Reading I :=
  iterate (mix g (Pi.single o 1) (weight W)) K
    (blend (flat I i j) (tilt g fun _ : I → Transverse i j => 1) (Z g))

theorem measurable_remain (i j : Fin N) : Measurable (remain g W o K i j) :=
  measurable_iterate _ (measurable_blend (flat I i j) (measurable_tilt g continuous_const)
    (measurable_Z g)) K

theorem blend_arms {G : (I → Transverse i j) → ℝ} (hG : Continuous G) (k : ℕ) (r : I → ℝ) :
    blend (flat I i j) (tilt g G) (value g (arms W o k)) r = (k.factorial : ℝ≥0∞) *
      iterate (mix g (Pi.single o 1) (weight W)) k (blend (flat I i j) (tilt g G) (Z g)) r := by
  rw [iterate_blend (flat I i j) _ k (measurable_tilt g hG) (measurable_Z g),
    ← blend_scale (flat I i j) (measurable_tilt g hG) (measurable_iterate _ (measurable_Z g) k)]
  exact blend_congr (flat I i j) fun s hs _ => value_arms g W o k hs

/-- The mass of the arms. -/
theorem moment_arms (h : i ≠ j) :
    ENNReal.ofReal (moment g h (fun _ => 1) (arms W o (K + 1))) =
      scale i j ^ Fintype.card I * (((K + 1).factorial : ℝ≥0∞) *
        cuts g a (weight W) (remain g W o K i j) 0 (Pi.single o 1) 1) := by
  rw [moment_flat g h continuous_const (fun _ => zero_le_one), blend_arms g W o continuous_const]
  rfl

/-- The traceless second moment is the mean time of the arms. -/
theorem moment_time (h : i ≠ j) (m : Residual i j) (x : I) :
    ENNReal.ofReal (moment g h (fun _ => 1)
        (X (Sum.inl x) * (X (Sum.inr x) * arms W o (K + 1)))) =
      2 * ENNReal.ofReal (moment g h (fun τ => τ x m ^ 2) (arms W o (K + 1))) +
        scale i j ^ Fintype.card I * (((K + 1).factorial : ℝ≥0∞) * (((K + 1 : ℕ) : ℝ≥0∞) *
          act (mix g (Pi.single x 1) (Pi.single o 1))
            (act (mix g (Pi.single x 1) (weight W)) (remain g W o K i j)) 1)) := by
  have hG : Continuous fun τ : I → Transverse i j => τ x m ^ 2 :=
    ((EuclideanSpace.proj m).continuous.comp (continuous_apply x)).pow 2
  have h₁ : Measurable (tilt g fun _ : I → Transverse i j => 1) := measurable_tilt g continuous_const
  let b := mix g (Pi.single o 1) (weight W)
  let S : Reading I := fun s => ENNReal.ofReal (s x) * Z g s
  have hS : Measurable S := (measurable_pi_apply x).ennreal_ofReal.mul (measurable_Z g)
  have hk := measurable_iterate b (measurable_Z g) K
  let D (R : Reading I) := act (mix g (Pi.single x 1) (Pi.single o 1))
    (act (mix g (Pi.single x 1) (weight W)) R)
  have hD : Measurable (D (iterate b K (Z g))) := measurable_act _ (measurable_act _ hk)
  have hl : blend (flat I i j) (tilt g fun _ : I → Transverse i j => 1)
      (value g (X (Sum.inl x) * (X (Sum.inr x) * arms W o (K + 1)))) 1 =
      ((K + 1).factorial : ℝ≥0∞) * (iterate b (K + 1)
        (blend (flat I i j) (tilt g fun _ : I → Transverse i j => 1) S) 1 +
          ((K + 1 : ℕ) : ℝ≥0∞) * D (remain g W o K i j) 1) := by
    have he : D (remain g W o K i j) = blend (flat I i j) (tilt g fun _ : I → Transverse i j => 1)
        (D (iterate b K (Z g))) := by
      change D (iterate b K _) = _
      rw [iterate_blend (flat I i j) b K h₁ (measurable_Z g)]
      change act _ (act _ _) = _
      rw [act_blend (flat I i j) _ h₁ hk, act_blend (flat I i j) _ h₁ (measurable_act _ hk)]
    rw [he, iterate_blend (flat I i j) b (K + 1) h₁ hS, ← blend_scale (flat I i j) h₁ hD,
      ← blend_add (flat I i j) h₁ (measurable_iterate b hS (K + 1)),
      ← blend_scale (F := fun s => iterate b (K + 1) S s + ((K + 1 : ℕ) : ℝ≥0∞) *
        D (iterate b K (Z g)) s) (flat I i j) h₁
        ((measurable_iterate b hS (K + 1)).add (hD.const_mul _))]
    refine blend_congr (flat I i j) fun s hs _ => ?_
    rw [value_square g hs, arms, value_arms g W o (K + 1) hs, mul_left_comm,
      square_iterate g (Pi.single o 1) (weight W) x (measurable_Z g) hs K]
  have hr : 2 * blend (flat I i j) (tilt g fun τ : I → Transverse i j => τ x m ^ 2)
      (value g (arms W o (K + 1))) 1 = ((K + 1).factorial : ℝ≥0∞) * iterate b (K + 1)
        (blend (flat I i j) (tilt g fun _ : I → Transverse i j => 1) S) 1 := by
    rw [blend_arms g W o hG, mul_left_comm, ← Marks.iterate_scale b (K + 1)
      (measurable_blend (flat I i j) (measurable_tilt g hG) (measurable_Z g))]
    exact congrArg (fun R => ((K + 1).factorial : ℝ≥0∞) * iterate b (K + 1) R 1)
      (funext fun r => isotropic g h m x r)
  rw [moment_flat g h continuous_const (fun _ => zero_le_one), hl,
    moment_flat g h hG (fun _ => sq_nonneg _), mul_left_comm 2, hr, ← mul_add, ← mul_add]

/-- The cuts of the first arm inside the table with double labels. -/
theorem moment_cuts (h : i ≠ j) (l : ℕ) :
    scale i j ^ Fintype.card I *
        cuts g a (weight W) (remain g W o K i j) (2 * l) (Pi.single o 1) 1 ≤
      ENNReal.ofReal (moment g h (fun _ => 1)
        (arms W o (K + 1) * (plus a ^ l * minus a ^ l))) := by
  have h₁ : Measurable (tilt g fun _ : I → Transverse i j => 1) := measurable_tilt g continuous_const
  rw [moment_flat g h continuous_const (fun _ => zero_le_one)]
  refine mul_le_mul_right ?_ _
  have hf : arms W o (K + 1) * (plus a ^ l * minus a ^ l) =
      X (Sum.inl o) * (outer W * (arms W o K * (plus a ^ l * minus a ^ l))) := by
    rw [arms, arms]
    ring
  rw [hf]
  refine le_trans ?_ (blend_mono (flat I i j) fun s hs _ => cuts_le g a W (arms W o K) l o hs)
  rw [← cuts_blend g (flat I i j) a _ _ _ h₁ (measurable_value g _)]
  refine cuts_mono g a _ _ _ zero_le_one fun s _ _ => ?_
  rw [blend_arms g W o continuous_const]
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast K.factorial_pos)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
