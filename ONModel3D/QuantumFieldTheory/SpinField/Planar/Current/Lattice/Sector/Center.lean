module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Recede
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Transfer

/-!
# Quadratic transfer with a half-integral center

The reading is odd under an inversion whose center need not be a lattice
site. The average with its translate is odd under inversion about the
origin. The remaining differences carry extra powers of the ratio of the
support radius to the distance.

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

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r L N : ℕ}
  {ζ : Site} {K : ℝ}

theorem determinant_negate (h : Determinant X) (σ : SpinConfiguration 2) :
    X (negate σ) = X σ := by
  have he (x : Site) (i : Fin 2) : (negate σ x).val i =
      ∑ j : Fin 2, (-1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (σ x).val j := by
    rw [negate_apply, Fin.sum_univ_two]
    fin_cases i <;> simp <;> rfl
  have hd := h (-1) (by simp) σ (negate σ) he
  rw [hd, Matrix.det_neg, Matrix.det_one]
  simp

theorem translate_negate (ζ : Site) (σ : SpinConfiguration 2) :
    move ζ (negate σ) = negate (move ζ σ) := negate_comp σ (ζ + ·)

theorem translate_back (ζ : Site) (σ : SpinConfiguration 2) :
    move ζ (move (-ζ) σ) = σ := by
  funext x
  simp [move]

theorem translate_neg (ζ : Site) (σ : SpinConfiguration 2) :
    move ζ (σ ∘ Neg.neg) = move (-ζ) σ ∘ Neg.neg := by
  funext x
  exact congrArg σ (neg_add ζ x)

theorem between_odd (h : ∀ σ : SpinConfiguration 2, X (σ ∘ Neg.neg) = -X (move ζ σ))
    (σ : SpinConfiguration 2) : between ζ X (σ ∘ Neg.neg) = -between ζ X σ := by
  change 1 / 2 * (X (σ ∘ Neg.neg) + X (move ζ (σ ∘ Neg.neg))) =
    -(1 / 2 * (X σ + X (move ζ σ)))
  rw [translate_neg, h, h, translate_back]
  ring

theorem neg_prediction (X : Observable) (n : ℕ) :
    prediction (fun σ => X (σ ∘ Neg.neg)) n = prediction X n := by
  rw [← Parity.full_point, Parity.reindex]
  exact prediction_signedPermutation X n _ _

theorem between_prediction (hb : IsBoundedObservable X)
    (h : ∀ σ : SpinConfiguration 2, X (σ ∘ Neg.neg) = -X (move ζ σ)) (n : ℕ) :
    prediction (between ζ X) n ≤ prediction X n := by
  have he : shift ζ X = (-1 : ℝ) • fun σ => X (σ ∘ Neg.neg) := by
    funext σ
    change X (move ζ σ) = -1 * X (σ ∘ Neg.neg)
    rw [h]
    ring
  have hp : prediction (shift ζ X) n = prediction X n := by
    rw [he, prediction_smul, neg_prediction]
    norm_num
  have ha := prediction_add_le hb (hb.translate ζ) n
  change prediction (X + shift ζ X) n ≤ _ + prediction (shift ζ X) n at ha
  rw [hp] at ha
  rw [between, prediction_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [ha]

/-- Decay of the average, from the estimate about the origin. -/
theorem between_decays (hν : IsFreeBoundaryState betaChi ν) {A D : ℝ} (hA : 0 < A)
    (hl : ∀ i, Loses (single i) K N) (hK : 0 ≤ K)
    (hm : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8 * r < s → mirror ν X s ≤ A * prediction X r)
    (hr : N ≤ r) (hr₀ : 0 < r) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hn : ∀ σ, X (negate σ) = X σ) (hζ : ζ ∈ box r)
    (ho : ∀ σ : SpinConfiguration 2, X (σ ∘ Neg.neg) = -X (move ζ σ))
    (hp : prediction X (2 * r) ≤ D * prediction X r) :
    Decays ν r 2 64 (A * 1024 * (12 * K * D) * prediction X r) (between ζ X) := by
  intro h hh
  have hZ : IsBoundedObservable (between ζ X) := (hb.add (hb.translate ζ)).smul _
  have hX := inBox_bounded ν hb hs
  have hz : InBox ν (2 * r) (between ζ X) := by
    rw [two_mul]
    exact ((hX.enlarge (Nat.le_add_right r r)).add (hX.move hν hζ)).smul _
  have hzn (σ) : between ζ X (negate σ) = between ζ X σ := by
    change 1 / 2 * (X (negate σ) + X (move ζ (negate σ))) =
      1 / 2 * (X σ + X (move ζ σ))
    rw [translate_negate, hn, hn]
  let ρ := h / 16
  have hρ : 2 * r ≤ ρ := by omega
  have h₁ := hm ρ (by omega) _ hZ.1 (hz.enlarge hρ).memLp (hz.enlarge hρ).dependsOn h (by omega)
  have h₂ := Loses.inversion hl hK (by omega : N ≤ 2 * r) hZ hz.dependsOn hzn
    (between_odd ho) hρ
  have h₃ := (between_prediction hb ho (2 * r)).trans hp
  have hle : (h : ℝ) ≤ 32 * (ρ : ℝ) := by exact_mod_cast (by omega : h ≤ 32 * ρ)
  have hpz := prediction_nonneg (between ζ X) ρ
  calc
    _ ≤ (32 * (ρ : ℝ)) ^ 2 * (A * prediction (between ζ X) ρ) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2) h₁ (mirror_nonneg ..) (by positivity)
    _ = A * 1024 * ((ρ : ℝ) ^ 2 * prediction (between ζ X) ρ) := by ring
    _ ≤ A * 1024 * (3 * K * ((((2 * r : ℕ) : ℝ)) ^ 2 * (D * prediction X r))) := by
      refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (by positivity)
      gcongr
    _ = _ := by push_cast; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
