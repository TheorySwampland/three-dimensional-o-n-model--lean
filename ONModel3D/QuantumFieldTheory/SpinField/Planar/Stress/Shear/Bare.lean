module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Converse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Positivity

/-! The unnormalized six-pair operator has a radial coefficient fixed
by its response to two magnetic points. Its strict positivity can be
detected by any nonzero separated word with a stress insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry MeasureTheory Scaling QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Shear

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}

/-- At this parameter the point splitting has coefficient one in front
of the unnormalized six-pair operator. -/
def bareUnit (Δ : ℝ) : ℝ := -(3 * Δ) / (8 * Real.pi)

theorem bareUnit_ne (hΔ : 0 < Δ) : bareUnit Δ ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)

theorem bare_coefficient (hΔ : 0 < Δ) :
    -(3 * Δ) / (8 * Real.pi * bareUnit Δ) = 1 := by
  rw [bareUnit, mul_div_cancel₀ _ (by positivity : 8 * Real.pi ≠ 0),
    div_self (neg_ne_zero.mpr (by positivity))]

/-- At least one mixed word with a tensor label has a nonzero value
somewhere off the diagonals. -/
def Visible (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∃ (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) (i : Fin n) (A : Tensor),
    l i = .inr A ∧ Function.Injective x ∧ G n l x ≠ 0

theorem visible_of_amplitude (hc : G.IsConformal (fun _ => Δ))
    (ha : threePointAmplitude hc 0 0 ≠ 0) : Visible G := by
  have hp := unit_ne_zero true
  refine ⟨3, ![.inr (polarization .shear), .inl 0, .inl 0],
    ![0, unitDiagonal true, -unitDiagonal true], 0, _, rfl,
    injective_three hp.symm (neg_ne_zero.mpr hp).symm (unit_opposite true), ?_⟩
  rw [triple_amplitude hc]
  exact mul_ne_zero (mul_ne_zero ha (by positivity)) (by norm_num [direction])

/-- A single nonzero word detects the entire three-point matrix. -/
theorem visible_iff (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    {B : ℝ} (hs : HasPointSplitting G Δ B) :
    Visible G ↔ threePointAmplitude hc 0 0 ≠ 0 := by
  refine ⟨?_, visible_of_amplitude hc⟩
  rintro ⟨n, l, x, i, A, hi, hx, hn⟩ he
  have hp : ScalarTrace (K 4) := fun j k _ hd =>
    kernel_pair_trace h.internal h.reconstruction.1 h.separated j k hd
  have hz : ∀ j k, threePointAmplitude hc j k = 0 := by
    intro j k
    rw [amplitude_trace hc hp hm hs j k, he, ite_self]
  exact hn (word_vanishes hc (pair_vanishes_of_amplitude hc hs hz) l hx i hi)

/-- Split a magnetic pair with unit prefactor. The shear limit exists
before making any nonvanishing assumption. -/
theorem bare_shear (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ (bareUnit Δ)) :
    Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 (threePointAmplitude hc 0 0)) := by
  have hK : ConformalFour (K 4) Δ := by
    intro l x hx
    refine ⟨?_, (h.primary 4 l x hx).2⟩
    simpa only [Nat.cast_ofNat] using (h.primary 4 l x hx).1
  have hp : ScalarTrace (K 4) := fun j k _ hd =>
    kernel_pair_trace h.internal h.reconstruction.1 h.separated j k hd
  have hlimit := weighted_square_of_response (B := bareUnit Δ) (c := threePointAmplitude hc 0 0)
    hK hm
  rw [bare_coefficient (one_half_pos.trans h.lower)] at hlimit
  simp only [one_mul] at hlimit
  apply hlimit
  intro s i
  have hi : threePointAmplitude hc i i = threePointAmplitude hc 0 0 := by
    rw [amplitude_trace hc hp hm hs i i, ite_eq_left rfl]
  rw [← hi, ← triple_amplitude hc]
  have hu := unit_ne_zero s
  exact hs 2 ![.inl i, .inl i] ![unitDiagonal s, -unitDiagonal s] 0
    (injective_three hu.symm (neg_ne_zero.mpr hu).symm (unit_opposite s))
    _ (polarization_symm .shear)

/-- The normalization of the entire mixed sector is specified by the
one measured three-point coefficient. -/
def canonical (hc : G.IsConformal (fun _ => Δ)) : ScalarStressKernel 2 (Fin 2) :=
  rescale (bareUnit Δ / threePointAmplitude hc 0 0) G

theorem canonical_splitting (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hs : HasPointSplitting G Δ (bareUnit Δ)) :
    HasPointSplitting (canonical hc) Δ (threePointAmplitude hc 0 0) := by
  have he := rescale_splitting (bareUnit Δ / threePointAmplitude hc 0 0) hs
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (bareUnit_ne hΔ)] at he
  exact he

theorem canonical_threePoint (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ (bareUnit Δ)) (hv : Visible G) :
    HasStressThreePoint (canonical hc) Δ :=
  threePoint_of_shear h (rescale_conformal _ hc)
    (fun l x hx => (rescale_spin _ _ l x).trans (hm l x hx))
    (canonical_splitting (one_half_pos.trans h.lower) hc hs)
    ((visible_iff h hc hm hs).mp hv) (bare_shear h hc hm hs)

theorem visible_iff_positive (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ (bareUnit Δ)) :
    Visible G ↔ 0 < threePointAmplitude hc 0 0 := by
  have hd := one_half_pos.trans h.lower
  exact ⟨fun hv => positive_of_splitting hd (rescale_conformal _ hc)
    (canonical_splitting hd hc hs) (canonical_threePoint h hc hm hs hv),
    fun hp => visible_of_amplitude hc hp.ne'⟩

/-- The raw radial square has a nonnegative limit. Its limiting value
can be zero only when the full separated tensor sector vanishes. -/
theorem bare_nonneg (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ (bareUnit Δ)) : 0 ≤ threePointAmplitude hc 0 0 := by
  by_cases hv : Visible G
  · exact ((visible_iff_positive h hc hm hs).mp hv).le
  · exact le_of_eq (not_ne_iff.mp (mt (visible_iff h hc hm hs).mpr hv)).symm

theorem visible_iff_shear (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ (bareUnit Δ)) :
    Visible G ↔ ∃ B : ℝ, 0 < B ∧ Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B) := by
  rw [visible_iff_positive h hc hm hs]
  have ht := bare_shear h hc hm hs
  refine ⟨fun hp => ⟨_, hp, ht⟩, ?_⟩
  rintro ⟨B, hp, hb⟩
  rwa [tendsto_nhds_unique ht hb]

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
