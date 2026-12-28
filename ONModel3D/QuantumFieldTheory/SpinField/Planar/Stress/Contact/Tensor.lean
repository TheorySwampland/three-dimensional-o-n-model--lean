module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Decompose

/-! Pass from the two mirror parities to every symmetric tensor, then sum
over the tensor entries and the magnetic labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open WallGate (Cost)

variable {ε F H d ζ σ ξ : ℝ} {T : Tensor} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

theorem tensor_estimate
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ)
    (htr : Truncation σ) (hσ : 0 < σ) (hs' : σ < 1)
    {f : Fin (n+1) → SpinTest 2} (hA : IsWindow A) (hT : T.IsSymm)
    (t : Fin 3 × Fin 3) :
    ParityEstimate ν Δ B z D a f A T t (σ - d - ζ) := by
  obtain ⟨m, U, hu, heq⟩ := exists_parity_sum hT
  have hp (p : Fin m) : ParityEstimate ν Δ B z D a f A (U p) t (σ - d - ζ) :=
    parity_estimate hν hS h hD hε hf hs hc he ha hd hd' hζ htr hσ hs' hA (hu p)
      (fun b k w => (heq Δ B z D b k (fun _ => w)).1 p) t
  unfold ParityEstimate at *
  filter_upwards [eventually_all.mpr hp] with R hR
  filter_upwards [eventually_all.mpr hR] with L hL
  choose C hC hc using hL
  have hC' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hC i).le)
  refine ⟨1 + ∑ i, C i, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hc] with k hk Z Y hy j bottom w hj l i
  let V := fun p => readTensor Δ B z D (a k) k (U p) (fun _ => w)
  have hv (p : Fin m) : IsBoundedObservable (V p) := readTensor_bounded _ _ _ _ _ _ _ _
  rw [(heq Δ B z D (a k) k (fun _ => w)).2, legPairing_sum ν V hv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Real.rpow_nonneg (shellSize_pos j).le _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => hk p Z Y hy j bottom w hj l i

theorem grid_power {t : Fin 3 × Fin 3}
    (hp : ParityEstimate ν Δ B z D a f A (Insertion.pair t) t ξ)
    (ha : Vanishing a) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (l : Fin n → Fin 2) (i : Fin n) :
    PowerBound a D ξ (fun k j bottom w =>
      gridSum (a k) (testWeight f A (legMask j bottom i) l t)
        (word ν Δ B z D (a k) k (slots (fun _ => w) l t))) := by
  obtain ⟨R, hR, hsup⟩ := (hp.and (exists_supports hf hA)).exists
  filter_upwards [hR] with L hL
  obtain ⟨C, hC, hc⟩ := hL
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [hc, ha.eventually_le_const one_pos] with k hk hb j bottom w hj
  obtain ⟨Z, Y, hy⟩ := hsup (a k) hb
  rw [gridSum_leg ν Δ B z D k (fun _ => w) hy.tensor (Y := fun _ => Y) hy.spin]
  exact hk Z Y hy j bottom w hj l i

theorem lattice_power
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ)
    (htr : Truncation σ) (hσ : 0 < σ) (hs' : σ < 1)
    (hf' : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (i : Fin n) :
    PowerBound a D (σ - d - ζ) (fun k j bottom w =>
      lattice ν Δ B z D (a k) k (fun _ => w) f A (legMask j bottom i)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold lattice
    refine PowerBound.sum (fun l => PowerBound.sum (fun t => ?_))
    exact grid_power
      (tensor_estimate hν hS h hD hε hf hs hc he ha hd hd' hζ htr hσ hs' hA
        (Insertion.pair_symm t) t) ha hf' hA l i

theorem lattice_tail
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ)
    (htr : Truncation σ) (hσ : 0 < σ) (hs' : σ < 1)
    (hξ : 0 < σ - d - ζ)
    (hf' : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) {w : Width} (hw : Fits D a w) :
    LatticeTail ν Δ B z D a (fun _ => w) f A (centerMask n) := by
  have hp := PowerBound.uniform
    (lattice_power hν hS h hD hε hf hs hc he ha hd hd' hζ htr hσ hs' hf' hA)
  obtain ⟨L, ⟨C, hC, hc⟩, hL⟩ := (hp.and (eventually_gt_atTop 0)).exists
  exact latticeTail_of_legs ha (fun _ => hw) hf' hA hL hC hξ
    (hc.mono fun k hk j bottom hj => hk j bottom w hj)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
