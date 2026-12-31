module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Norm
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Transfer

/-! Apply the reverse comparison after normalization. A large local
moment supplies both integrability estimates in the interpolation.
The third moment needs only the fourth, the sixth only the tenth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse

open Filter MeasureTheory Direction
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
open Synchronous (Reading)
open scoped Topology ENNReal

variable {ι : Type*} {l : Filter ι} {β : ℝ} {ν : Law} {k P : ℕ}
    {n : ι → ℕ} {X : ι → Reading} {w : ι → ℝ}

theorem local_zero (hν : Row β ν) (hn : Tendsto n l atTop)
    (hX : ∀ᶠ i in l, DependsOn (X i) (box (n i) : Set Site))
    (hk : 2 ≤ k) (hP : k*2 ≤ P)
    (hb : ∃ B : ℝ, ∀ᶠ i in l, moment (freeCube β (n i)) P (X i) ≤ B)
    (ht : Tendsto (fun i => moment ν 2 (X i)) l (𝓝 0)) :
    Tendsto (fun i => moment (freeCube β (n i)) ((k+1:ℕ) : ℝ≥0∞) (X i)) l (𝓝 0) := by
  obtain ⟨B,hB⟩ := hb
  have hi (i : ι) (μ : Law) (r : ℕ) :
      Integrable (fun σ => X i σ ^ r) μ.toMeasure :=
    ((X i).continuous.pow r).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu (r : ℕ) (hr : 0 < r) (hr' : r ≤ P) :
      ∀ᶠ i in l, (∫ σ, |X i σ| ^ r ∂(freeCube β (n i)).toMeasure) ≤ B^r := by
    filter_upwards [hB] with i h
    rw [← moment_pow _ _ hr]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg ((moment_mono _ _
      (by exact_mod_cast hr' : (r:ℝ≥0∞) ≤ P)).trans h) _
  have h₄ : ∀ᶠ i in l, (∫ σ, X i σ ^ 4 ∂(freeCube β (n i)).toMeasure) ≤ B^4 := by
    simpa only [Even.pow_abs (by decide : Even 4)] using hu 4 (by decide) (by omega)
  have h₂ : Tendsto (fun i => ∫ σ, X i σ ^ 2 ∂ν.toMeasure) l (𝓝 0) := by
    have h := ht.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    refine h.congr fun i => ?_
    simpa only [Nat.cast_ofNat, sq_abs] using moment_pow ν (X i) (by decide : 0 < 2)
  have h := integral_zero (X := fun i => X i) (k := k) hν hn
    (hX.mono fun i hx => ⟨(X i).continuous.measurable,hx,hi _ _ _,hi _ _ _,hi _ _ _,
      ((X i).continuous.abs.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)⟩)
    ⟨_,h₄⟩ ⟨_,hu (k*2) (by omega) hP⟩ h₂
  have hpow : 0 < ((k+1:ℕ):ℝ)⁻¹ := by positivity
  have h' := h.rpow_const (.inr hpow.le)
  rw [Real.zero_rpow hpow.ne'] at h'
  exact h'.congr fun i => (moment_eq _ _ (Nat.succ_pos k)).symm

theorem normalized (hν : Row β ν) (hn : Tendsto n l atTop)
    (hX : ∀ᶠ i in l, DependsOn (X i) (box (n i) : Set Site))
    (hw : ∀ᶠ i in l, 0 < w i) (hk : 2 ≤ k) (hP : k*2 ≤ P)
    (hb : ∃ B : ℝ, ∀ᶠ i in l, moment (freeCube β (n i)) P (X i) ≤ B * w i)
    (ht : Tendsto (fun i => moment ν 2 (X i) / w i) l (𝓝 0)) :
    Tendsto (fun i => moment (freeCube β (n i)) ((k+1:ℕ) : ℝ≥0∞) (X i) / w i) l
      (𝓝 0) := by
  obtain ⟨B,hB⟩ := hb
  let Y (i : ι) : Reading := (w i)⁻¹ • X i
  have hy : ∀ᶠ i in l, DependsOn (Y i) (box (n i) : Set Site) :=
    hX.mono fun i hx _ _ he => congrArg ((w i)⁻¹ * ·) (hx he)
  have hu : ∀ᶠ i in l, moment (freeCube β (n i)) P (Y i) ≤ B := by
    filter_upwards [hw,hB] with i h b
    unfold Y
    rw [moment_div _ _ _ h.le]
    exact (div_le_iff₀ h).mpr b
  have hv : Tendsto (fun i => moment ν 2 (Y i)) l (𝓝 0) :=
    ht.congr' (hw.mono fun i h => (moment_div ν (X i) 2 h.le).symm)
  exact (local_zero hν hn hy hk hP ⟨B,hu⟩ hv).congr'
    (hw.mono fun i h => moment_div _ (X i) _ h.le)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse
end
