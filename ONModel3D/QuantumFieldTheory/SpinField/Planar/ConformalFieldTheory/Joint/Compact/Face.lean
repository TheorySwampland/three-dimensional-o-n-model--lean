module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.AxialWord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Unit

/-!
# Six magnetic pairs at a prescribed physical width

The splitting of the stress tensor is a combination of twelve magnetic
words. On the lattice they form one local observable. In the unit of the
splitting it is a multiple of the template at the same number of lattice
steps. This factor tends to one when the spacing vanishes at fixed width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open Stress (position offset faceDirection)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Shell.Visitor (physical physical_eq ratio ratio_pos ratio_tendsto width
  width_tendsto spread_tendsto)
open Joint.Limit (Legs ends front front_product observable_spin word_integrable)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Critical.Interaction.Kernel 2} {Δ B h₀ : ℝ}
    {U : LocalTensor} {D : Calibration} {u : Part → ℝ} {a : ℕ → Spacing} {G : Mixed}
    {T : Stress.Tensor} {n : ℕ}

/-- The coefficient of the six pairs at half-width h. -/
def faceScale (Δ B h : ℝ) : ℝ := (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * h) ^ (2 * Δ - 3) / 2)

/-- The two spin components at both ends of the six face diagonals. -/
def faceLegs (Δ B h : ℝ) (T : Stress.Tensor) : Legs (Fin 3 × Bool × Fin 2) where
  weight i := faceScale Δ B h * Stress.weight T i.1 i.2.1
  arm i := h • faceDirection i.1 i.2.1
  first i := i.2.2
  second i := i.2.2

theorem faceLegs_split (G : Mixed) (Δ B h : ℝ) (T : Stress.Tensor) (l : Fin n → Label) :
    (faceLegs Δ B h T).split G l = splitTensor G Δ B h T l := by
  funext x
  simp only [Legs.split, Fintype.sum_prod_type, faceLegs, splitTensor, faceScale, Legs.label,
    ends, Finset.mul_sum, mul_assoc]

/-- The six scalar products without a unit, at m lattice steps. -/
def faces (m : ℕ) (T : Stress.Tensor) : Observable := fun σ =>
  ∑ k : Fin 3, ∑ s : Bool, Stress.weight T k s *
    ⟪(σ (offset m k s)).val, (σ (-offset m k s)).val⟫_ℝ

/-- The six pairs around the first position are one insertion there. -/
theorem faceLegs_read (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (Δ B h : ℝ)
    (T : Stress.Tensor) (b : Spacing) (m : ℕ) (l : Fin n → Label) (v : Fin (n + 1) → Site) :
    (faceLegs Δ B h T).read ν z U b (fun i => offset m i.1 i.2.1) l v =
      Transfer.productWord ν (front z U b ((faceScale Δ B h * (z b).val ^ 2) • faces m T) l)
        (v + Pi.single 0 0) := by
  simp only [Legs.read, latticeCorrelation, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (word_integrable hU _ _ _ _).const_mul _,
    Transfer.productWord]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [front_product]
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succ (n := n), Legs.label, ends,
    faceLegs, Fin.cons_zero, Fin.cons_succ, observable_spin, Pi.smul_apply, smul_eq_mul, faces,
    QFTInfra.LatticeMaximalCorrelation.translate, add_zero, Fin.tail, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul,
    ← sub_eq_add_neg]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The physical template is the same observable at its own width. -/
theorem physical_faces (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (R : ℕ+)
    (T : Stress.Tensor) : physical Δ B z b R T =
      (faceScale Δ B (Real.sqrt 2 * b.val * R.val) * (z b).val ^ 2) • faces R.val T := by
  funext σ
  simp only [physical, Stress.stress, zero_add, zero_sub, faces, faceScale, Pi.smul_apply,
    smul_eq_mul]

/-- With constant factors a growing width gives the bare template. -/
theorem readTensor_growing (hu : ∀ c, u c ≠ 0) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (b : Spacing) (k : ℕ) (T : Stress.Tensor) (R : ℕ → ℕ+) :
    readTensor Δ B z (constantNormalization D u) b k T (fun _ => .growing R) =
      (-(b.val⁻¹) ^ 3) • template Δ B z (R k) T := by
  have he : template Δ B z (R k) T = template Δ B z (R k) (Stress.Fixed.component T .diagonal) +
      template Δ B z (R k) (Stress.Fixed.component T .shear) := by
    rw [← (template_linear _ _ _ _).map_add]
    simp only [Stress.Fixed.component, add_sub_cancel]
  have hc (c : Part) : multiplier (constantNormalization D u) b c * u c = -(b.val⁻¹) ^ 3 := by
    simp only [multiplier, constantNormalization, div_mul_cancel₀ _ (hu c)]
  rw [he, smul_add]
  simp only [readTensor, readPart, smul_smul]
  change (_ * u .diagonal) • _ + (_ * u .shear) • _ = _
  rw [hc, hc]

/-- The unit of the splitting against the unit of the template. -/
def faceRatio (Δ : ℝ) (z : Spacing → Spacing) (h : ℝ) (b : Spacing) (R : ℕ+) : ℝ :=
  (h / (Real.sqrt 2 * b.val * R.val)) ^ (2 * Δ - 3) / ratio Δ z b R

theorem faces_template (hu : ∀ c, u c ≠ 0) (B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (hh : 0 < h₀) (b : Spacing) (k : ℕ) (T : Stress.Tensor) (R : ℕ → ℕ+) :
    (faceScale Δ B h₀ * (z b).val ^ 2) • faces (R k).val T = faceRatio Δ z h₀ b (R k) •
      readTensor Δ B z (constantNormalization D u) b k T (fun _ => .growing R) := by
  have hb : 0 < b.val := b.property
  have hR : (0 : ℝ) < (R k).val := Nat.cast_pos.mpr (R k).pos
  have hw : 0 < Real.sqrt 2 * b.val * (R k).val := by positivity
  have hr := (ratio_pos Δ z b (R k)).ne'
  have he : (2 * h₀) ^ (2 * Δ - 3) = (h₀ / (Real.sqrt 2 * b.val * (R k).val)) ^ (2 * Δ - 3) *
      (2 * (Real.sqrt 2 * b.val * (R k).val)) ^ (2 * Δ - 3) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [readTensor_growing hu, physical_eq, physical_faces, smul_smul, smul_smul]
  congr 1
  rw [faceRatio, ← mul_assoc, div_mul_cancel₀ _ hr, faceScale, faceScale, he]
  ring

/-- At a fixed physical width the two units agree in the limit. -/
theorem faceRatio_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (hh : 0 < h₀) :
    Tendsto (fun k => faceRatio Δ z h₀ (a k) (width (h₀ / Real.sqrt 2) (a k))) atTop (𝓝 1) := by
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have ht : 0 < h₀ / Real.sqrt 2 := div_pos hh h₂
  have hs := spread_tendsto ha ht
  have hr := ratio_tendsto hν hS h (width_tendsto ha ht) ht hs
  have hw := (tendsto_const_nhds (x := h₀)).div (hs.const_mul (Real.sqrt 2))
    (by positivity)
  rw [mul_div_cancel₀ _ h₂.ne', div_self hh.ne'] at hw
  have hp := (hw.rpow_const (p := 2 * Δ - 3) (Or.inl one_ne_zero)).div hr one_ne_zero
  rw [Real.one_rpow, div_one] at hp
  refine hp.congr fun k => ?_
  simp only [Pi.div_apply, faceRatio, Stress.Fixed.Gap.spread, mul_assoc]

theorem faceArm_tendsto (ha : Vanishing a) (hh : 0 < h₀) (k : Fin 3) (s : Bool) :
    Tendsto (fun j => position (a j) (offset (width (h₀ / Real.sqrt 2) (a j)).val k s)) atTop
      (𝓝 (h₀ • faceDirection k s)) := by
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have hs := ((spread_tendsto ha (div_pos hh h₂)).const_mul (Real.sqrt 2)).smul_const
    (faceDirection k s)
  rw [mul_div_cancel₀ _ h₂.ne'] at hs
  refine hs.congr fun j => ?_
  rw [Stress.position_offset, mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
