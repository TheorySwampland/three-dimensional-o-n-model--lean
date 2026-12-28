module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Model

/-! # Amplitude lattice comparison for two complementary colors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

variable {V E : Type} [DecidableEq V]

/-- The amplitude on a sign-only vertex is one in either color. -/
def raised (D : Finset V) (u : V → I) (i : V) : I := if i ∈ D then 1 else u i

theorem continuous_raised (D : Finset V) : Continuous (raised D) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ D
  · simp only [raised, ite_eq_left hi]
    exact continuous_const
  · simp only [raised, ite_eq_right hi]
    exact continuous_apply _

theorem monotone_raised (D : Finset V) : Monotone (raised D) := by
  intro u v h i
  by_cases hi : i ∈ D
  · simp [raised, hi]
  · simpa only [raised, ite_eq_right hi] using h i

theorem raised_block (D : Finset V) {P : (V → I) → ℝ} (hp : BlockPartition P) :
    BlockPartition (fun u => P (raised D u)) := by
  refine ⟨hp.continuous.comp (continuous_raised D), fun _ => hp.pos _, ?_⟩
  intro u v
  have hi : raised D (u ⊓ v) = raised D u ⊓ raised D v := by
    funext i
    by_cases h : i ∈ D <;> simp [raised, h]
  have hs : raised D (u ⊔ v) = raised D u ⊔ raised D v := by
    funext i
    by_cases h : i ∈ D <;> simp [raised, h]
  rw [hi, hs]
  exact hp.lattice _ _

section

variable [Fintype V] [Fintype E] {J L : E → ℝ}

theorem enlarge_ratio (x y : E → V) (hJ : 0 ≤ J) (hL : J ≤ L) :
    Monotone (fun u => signPartition x y L u / signPartition x y J u) := by
  intro u v huv
  rw [div_le_div_iff₀ (signPartition_pos _ _ _ _) (signPartition_pos _ _ _ _), mul_comm _ (signPartition x y J u)]
  have hb (w) : bondStrength x y J w ≤ bondStrength x y L w :=
    fun e => mul_le_mul_of_nonneg_right (hL e)
      (mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _))
  apply sign_partition_lattice _ (bondStrength_nonneg _ _ hJ u) (hb u)
    (monotone_bondStrength _ _ hJ huv)
  have he (w) : bondStrength x y L w - bondStrength x y J w = bondStrength x y (L-J) w := by
    funext e
    simp only [bondStrength, Pi.sub_apply, sub_mul]
  rw [he, he]
  exact monotone_bondStrength _ _ (sub_nonneg.mpr hL) huv

end

section

omit [DecidableEq V]

variable [Fintype V]

def mean (f : (V → I) → ℝ) : ℝ := ∫ u, f u ∂Measure.pi fun _ => amplitudePrior

theorem mean_pos {W : (V → I) → ℝ} (hw : BlockPartition W) : 0 < mean W := by
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun u => (hw.pos u).le)
    (hw.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [show Function.support W = Set.univ from Set.eq_univ_of_forall fun u => (hw.pos u).ne',
    measure_univ]
  exact zero_lt_one

theorem transfer {W U F G : (V → I) → ℝ} (hw : BlockPartition W)
    (hu : BlockPartition U) (hr : Monotone (fun x => U x / W x))
    (hc : Continuous F) (hg : Continuous G) (hf : Monotone F) (hle : F ≤ G) {δ : ℝ}
    (h : mean (fun u => U u * G u) ≤ δ * mean U) :
    mean (fun u => W u * F u) ≤ δ * mean W := by
  have h₁ := Critical.AmplitudeGrid.association amplitudePrior hw.continuous hc
    (hu.continuous.div hw.continuous (fun u => (hw.pos u).ne'))
    (fun u => (hw.pos u).le) hw.lattice hf hr
  have hz (u) : U u / W u * W u = U u := div_mul_cancel₀ _ (hw.pos u).ne'
  simp only [Pi.div_apply, mul_assoc, hz] at h₁
  have h₂ : mean (fun u => F u * U u) ≤ mean (fun u => U u * G u) := by
    refine integral_mono ((hc.fun_mul hu.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((hu.continuous.fun_mul hg).integrable_of_hasCompactSupport
        (.of_compactSpace _)) fun u => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hle u) (hu.pos u).le
  apply le_of_mul_le_mul_right _ (mean_pos hu)
  rw [show (fun u => W u * F u) = (fun u => F u * W u) from funext fun _ => mul_comm _ _]
  refine h₁.trans ?_
  rw [mul_comm δ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans h) (mean_pos hw).le

omit [Fintype V] in
theorem combine_ratio {P Q P' Q' : (V → I) → ℝ}
    (hp : BlockPartition P) (hq : BlockPartition Q)
    (hp' : BlockPartition P') (hq' : BlockPartition Q')
    (hl : Monotone (fun u => P' u / P u)) (hr : Monotone (fun u => Q u / Q' u)) :
    Monotone (fun u => (P' u * Q' (otherBlock u)) / (P u * Q (otherBlock u))) := by
  simp only [← div_mul_div_comm]
  intro u v h
  have H := hr (antitone_otherBlock h)
  rw [div_le_div_iff₀ (hq'.pos _) (hq'.pos _)] at H
  exact mul_le_mul (hl h)
    ((div_le_div_iff₀ (hq.pos _) (hq.pos _)).mpr (by simpa only [mul_comm] using H))
    (div_pos (hq'.pos _) (hq.pos _)).le (div_pos (hp'.pos _) (hp.pos _)).le

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
