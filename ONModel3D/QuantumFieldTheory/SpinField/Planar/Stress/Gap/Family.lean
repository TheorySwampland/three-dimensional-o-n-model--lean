module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Window

/-!
# Diagonal sequences of signed templates

The integer wall used for prediction is taken as the support radius.
Rescaling a template by the inverse of a divergent prediction then
gives a magnetic null sequence, with exactly the same support radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

variable {a b A : ℝ} {R : ℕ → ℕ+}

/-- The sequential criterion for a magnetic limit on the bands. -/
theorem Local.presents_of_continuous (hg : ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m},
      Function.Injective (withCenter y) → ContinuousAt (target G c l) y)
    (hp : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ m : ℕ, ∀ l : Fin m → Fin 2,
      ∀ y : Config 2 m, Function.Injective (withCenter y) →
      ∀ x : ℕ → Fin m → Site, Tendsto (fun j => position (mesh (n (φ j))) ∘ x j) atTop (𝓝 y) →
        Tendsto (fun j => pairing ν (Z.X (φ j)) (spinWord z (mesh (n (φ j))) l (x j)))
          atTop (𝓝 (a * target G c l y))) : Z.Presents ν z G a := by
  intro J d hd
  refine (eventually_all_finite (Set.finite_Iic J)).mpr fun m _ =>
    eventually_all.mpr fun l => ?_
  exact compact_approximation (n := n) (f := fun y => a * target G c l y)
    (fun y hy => (hg l (band_distinct hy)).const_mul a)
    (fun y _ => by simpa only [sub_self, abs_zero] using hd)
    (fun φ hφ y hy => hp φ hφ m l y (band_distinct hy))

theorem Local.presents_of_tendsto (hg : G.IsConformal (fun _ => Δ))
    (hp : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ m : ℕ, ∀ l : Fin m → Fin 2,
      ∀ y : Config 2 m, Function.Injective (withCenter y) →
      ∀ x : ℕ → Fin m → Site, Tendsto (fun j => position (mesh (n (φ j))) ∘ x j) atTop (𝓝 y) →
        Tendsto (fun j => pairing ν (Z.X (φ j)) (spinWord z (mesh (n (φ j))) l (x j)))
          atTop (𝓝 (a * target G c l y))) : Z.Presents ν z G a :=
  Local.presents_of_continuous (fun {_} l {_} hy => target_continuousAt hg c l hy) hp

/-- Multiply by a scalar depending on the mesh. -/
def Local.scale (Z : Local c n) (s : ℕ → ℝ) : Local c n where
  X j := s j • Z.X j
  r := Z.r
  admissible j := (Z.admissible j).smul _
  support j := support_smul (Z.support j) _
  shrinks := Z.shrinks

theorem Local.Presents.scale_of_continuous (hp : Z.Presents ν z G a) (hg : ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m},
      Function.Injective (withCenter y) → ContinuousAt (target G c l) y)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 b)) :
    (Z.scale s).Presents ν z G (b * a) := by
  refine Local.presents_of_continuous hg fun φ hφ _ l y hy x hx => ?_
  simp only [Local.scale, pairing_smul, mul_assoc]
  exact (hs.comp hφ).mul ((hp.along hφ).tendsto l x hy hx (hg l hy))

theorem Local.Presents.scale (hp : Z.Presents ν z G a) (hg : G.IsConformal (fun _ => Δ))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 b)) :
    (Z.scale s).Presents ν z G (b * a) :=
  hp.scale_of_continuous (fun {_} l {_} hy => target_continuousAt hg c l hy) hs

/-- An exact cubic control through the last wall on each mesh suffices
for a degree-three bound at every fixed physical fraction. -/
theorem Local.degree_of_cube (Z : Local c n) (hn : Tendsto n atTop atTop)
    (hA : 0 ≤ A) (hp : ∀ᶠ j in atTop, ∀ k, Z.r j ≤ k → k ≤ n j →
      (k : ℝ) ^ 3 * prediction (Z.X j) k ≤ (n j : ℝ) ^ 3 * A) : Z.Degree 3 := by
  refine ⟨A + 1, by positivity, fun u hu hu' => ?_⟩
  have ht : Tendsto (fun j => (⌊u * n j⌋₊ : ℝ) / n j) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  have hw := ((ht.inv₀ hu.ne').pow 3).const_mul A
  have hu₃ : (u⁻¹) ^ 3 = u ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg hu.le, inv_pow]
    norm_num
  rw [hu₃] at hw
  have he := hw.eventually_le_const
    (mul_lt_mul_of_pos_right (lt_add_one A) (Real.rpow_pos_of_pos hu _))
  filter_upwards [Z.support_fraction hu, he, hp,
    (fraction_grows hn hu).eventually (eventually_gt_atTop 0)] with j hr hj hpred hk
  let k := ⌊u * n j⌋₊
  have hl : k ≤ n j :=
    (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) hu'.le)).trans_eq (Nat.floor_natCast _)
  refine le_trans ?_ hj
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [inv_div, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hk' _), mul_comm, mul_comm A]
  exact hpred k hr hl

/-- Growth in the scale parameter and accuracy in the magnetic tests
are chosen on the same subsequence. -/
structure Family (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (G : ScalarStressKernel 2 (Fin 2)) (c : Part)
    (n : ℕ → ℕ) (R : ℕ → ℕ+) : Prop where
  large : ∀ j, (j + 1) * (16 * (R j).val) ≤ n j
  accurate : ∀ j, Approximates ν z G c 1 j (n j) (trial Δ B z c (mesh (n j)) (R j))
    (1 / ((j : ℝ) + 1))

namespace Family

variable (h : Family ν Δ B z G c n R)

include h in
theorem grows : Tendsto n atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_id
  intro i
  exact (Nat.le_succ i).trans ((Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 16) (R i).pos)).trans (h.large i))

def localTrial : Local c n where
  X j := trial Δ B z c (mesh (n j)) (R j)
  r j := 16 * (R j).val
  admissible j := (admissible_template Δ B z (R j) c).smul _
  support j := support_smul (dependsOn_box_mono
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)) (template_dependsOn _ _ _ _ _)) _
  shrinks L := by
    filter_upwards [eventually_ge_atTop L] with j hj
    exact (Nat.mul_le_mul_right _ (hj.trans (Nat.le_succ j))).trans (h.large j)

theorem presents : h.localTrial.Presents ν z G 1 := by
  intro J d hd
  filter_upwards [eventually_ge_atTop J,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hd] with j hj hj'
  exact (h.accurate j).mono hj hj'

theorem prediction_eq (j k : ℕ) :
    prediction (h.localTrial.X j) k =
      (n j : ℝ) ^ 3 * prediction (template Δ B z (R j) (polarization c)) k := by
  have hn : 0 < n j := (Nat.mul_pos (Nat.succ_pos j)
    (Nat.mul_pos (by decide : 0 < 16) (R j).pos)).trans_le (h.large j)
  simp only [localTrial, trial, prediction_smul, abs_neg, mesh_val hn, inv_inv,
    abs_of_nonneg (show 0 ≤ (n j : ℝ) ^ 3 by positivity)]

end Family


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
