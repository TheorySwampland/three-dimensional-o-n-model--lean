module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Center

/-!
# Quadratic transfer from the detection of odd windows

This closes the finite part of the argument. The only remaining premise
is the estimate for two uniform windows with odd color counts.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.LatticeMaximalCorrelation renaming translate → move
open PointSplitting (Determinant QuadraticTransfer)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r L N : ℕ}
  {ζ : Site} {K : ℝ}

/-- All four terms of the splitting decay quadratically in the mirror norm. -/
theorem inversion_decays (hν : IsFreeBoundaryState betaChi ν) {A D : ℝ} (hA : 0 < A)
    (hD : 0 < D) (hl : ∀ i, Loses (single i) K N) (hK : 0 ≤ K)
    (hm : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8 * r < s → mirror ν X s ≤ A * prediction X r)
    (hr : N ≤ r) (hr₀ : 0 < r) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hn : ∀ σ, X (negate σ) = X σ) (hζ : ζ ∈ box r)
    (ho : ∀ σ : SpinConfiguration 2, X (σ ∘ Neg.neg) = -X (move ζ σ))
    (hp : prediction X (2 * r) ≤ D * prediction X r) :
    let B := A * 1024 * (12 * K * D)
    let c := 3 * rate
    Decays ν r 2 1024 ((B + (c * 3 ^ 2 * B + (c * 3 ^ 2 * (c * 3 ^ 2 * B) +
      c * 3 ^ 2 * (c * 3 ^ 1 * (c * 3 ^ 0 * A))))) * prediction X r) X := by
  intro B c
  have hq := prediction_nonneg X r
  have hc : 0 < c := mul_pos (by norm_num) rate_pos
  have hB : 0 ≤ B := by positivity
  have hx := inBox_bounded ν hb hs
  have hz : InBox ν (2 * r) (between ζ X) := by
    rw [two_mul]
    exact ((hx.enlarge (Nat.le_add_right r r)).add (hx.move hν hζ)).smul _
  have hz₁ : InBox ν (3 * r) (recede ζ (between ζ X)) := by
    simpa only [show 2 * r + r = 3 * r by ring] using recede_local hν hz hζ
  have hz₂ : InBox ν (4 * r) (recede ζ (recede ζ (between ζ X))) := by
    simpa only [show 3 * r + r = 4 * r by ring] using recede_local hν hz₁ hζ
  have hx₀ : InBox ν (1 * r) X := by rwa [one_mul]
  have hx₁ : InBox ν (2 * r) (recede ζ X) := by
    simpa only [show 1 * r + r = 2 * r by ring] using recede_local hν hx₀ hζ
  have hx₂ : InBox ν (3 * r) (recede ζ (recede ζ X)) := by
    simpa only [show 2 * r + r = 3 * r by ring] using recede_local hν hx₁ hζ
  have hx₃ : InBox ν (4 * r) (recede ζ (recede ζ (recede ζ X))) := by
    simpa only [show 3 * r + r = 4 * r by ring] using recede_local hν hx₂ hζ
  have h₀ := between_decays hν hA hl hK hm hr hr₀ hb hs hn hζ ho hp
  have h₁ := h₀.recede hν hz hζ hr₀ (by norm_num) (by norm_num)
  have h₂ := (h₁.lower (by positivity) hr₀ (by norm_num)).recede hν hz₁ hζ hr₀
    (by norm_num) (by norm_num)
  have g₀ : Decays ν r 0 9 (A * prediction X r) X := by
    intro h hh
    rw [pow_zero, pow_zero, one_mul, mul_one]
    exact hm r hr₀ X hx.measurable hx.memLp hx.dependsOn h (by omega)
  have g₁ := g₀.recede hν hx₀ hζ hr₀ (by norm_num) (by norm_num)
  have g₂ := g₁.recede hν hx₁ hζ hr₀ (by norm_num) (by norm_num)
  have g₃ := g₂.recede hν hx₂ hζ hr₀ (by norm_num) (by norm_num)
  have e₁ := (h₁.lower (by positivity) hr₀ (by norm_num)).mono (by norm_num : 4 * 64 ≤ 1024)
  have e₂ := (h₂.lower (by positivity) hr₀ (by norm_num)).mono
    (by norm_num : 4 * (4 * 64) ≤ 1024)
  have e₃ := (g₃.lower (by positivity) hr₀ (by norm_num)).mono
    (by norm_num : 4 * (4 * (4 * 9)) ≤ 1024)
  have hbig {k : ℕ} (hk : k ≤ 1024) {Y : Observable} (hY : InBox ν (k * r) Y) :
      InBox ν (1024 * r) Y := hY.enlarge (Nat.mul_le_mul_right r hk)
  have hs₁ := e₂.add e₃ hν (hbig (by norm_num) hz₂) (hbig (by norm_num) hx₃)
  have hs₂ := e₁.add hs₁ hν (hbig (by norm_num) hz₁)
    ((hbig (by norm_num) hz₂).add (hbig (by norm_num) hx₃))
  have hs₃ := (h₀.mono (by norm_num : 64 ≤ 1024)).add hs₂ hν (hbig (by norm_num) hz)
    ((hbig (by norm_num) hz₁).add ((hbig (by norm_num) hz₂).add (hbig (by norm_num) hx₃)))
  rw [← split] at hs₃
  intro h hh
  refine (hs₃ h hh).trans_eq ?_
  unfold B c
  ring

/-- Quadratic transfer, with odd detection as the only open premise. -/
theorem quadraticTransfer (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hs : Report.SingleBox ν) (hd : OddDetection ν) : QuadraticTransfer := by
  obtain ⟨K, hK, N, hl⟩ := normal_loses hν ht hs hd
  obtain ⟨A, hA, hm⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨C, hC, hw⟩ := Shell.transfers hν ht (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨D, hD, hp⟩ := predictionComparison ht
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hw.and hp)
  let B := A * 1024 * (12 * K * D)
  let c := 3 * rate
  let E := B + (c * 3 ^ 2 * B + (c * 3 ^ 2 * (c * 3 ^ 2 * B) +
    c * 3 ^ 2 * (c * 3 ^ 1 * (c * 3 ^ 0 * A))))
  have hc : 0 < c := mul_pos (by norm_num) rate_pos
  have hE : 0 < E := by positivity
  refine ⟨max (1024 ^ 2 * D) (C * (512 ^ 2 * D + E)), lt_max_of_lt_left (by positivity),
    max N (max M 1), ?_⟩
  rintro r hr X hb hx hdet ⟨ζ, hζ, ho⟩ L hL
  have hr₀ : 0 < r := by omega
  have hrM : M ≤ r := by omega
  have hq := prediction_nonneg X r
  have hpk (k : ℕ) (hk : r ≤ k) : prediction X k ≤ D * prediction X r :=
    (hM r hrM).2 X hb hx k hk
  have hdec := inversion_decays hν hA hD (fun i => hl.axis i) hK.le hm (by omega : N ≤ r) hr₀
    hb hx (determinant_negate hdet) hζ ho (hpk (2 * r) (by omega))
  rcases le_or_gt (2 * (512 * r)) L with h | h
  · have h₁ := (hM (512 * r) (by omega)).1 L h X hb (dependsOn_box_mono (by omega) hx)
      (E * prediction X r * (r : ℝ) ^ 2) (by positivity) (fun s hs _ => by
        rw [Real.rpow_two]
        exact hdec s (by omega))
    rw [Real.rpow_two, Real.rpow_two] at h₁
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have h₂ := hpk (512 * r) (by omega)
    calc
      _ ≤ C * ((((512 * r : ℕ) : ℝ)) ^ 2 * (D * prediction X r) +
          E * prediction X r * (r : ℝ) ^ 2) := by gcongr
      _ = _ := by push_cast; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hl' : (L : ℝ) ≤ 1024 * r := by exact_mod_cast (by omega : L ≤ 1024 * r)
    calc
      _ ≤ (1024 * (r : ℝ)) ^ 2 * (D * prediction X r) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2) (hpk L hL)
          (prediction_nonneg _ _) (by positivity)
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
