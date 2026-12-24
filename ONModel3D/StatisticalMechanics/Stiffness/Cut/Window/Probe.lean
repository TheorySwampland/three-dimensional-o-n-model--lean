module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Window.Modulus

/-! The scaled Ward field of a test with compact support in an open half-space is
a finite combination of bounded readings of single bonds. The bonds lie at a
macroscopic distance from the plane, and the total weight has the order of the
power `3/2` of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Window

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Test Compact jointField currentField spinField sampleNorm bondPoint bondTest)
open PhaseDiagram (LatticeBond)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale samplePoint fluctuation directionTest
  sampleConstant sampleConstant_pos hasSum_atom atom_apply directionTest_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {T : SpinSpace N →L[ℝ] SpinSpace N} {v y : SpinSpace N} {w : Test}

/-- The current coefficient of a bond. -/
def flow (r : Scale) (w : Test) (e : LatticeBond) : ℝ :=
  r.val ^ (-(3:ℝ)/2) * w (some e.2) (bondPoint r e.2 e.1)

/-- The spin coefficient of a bond. A site is read with its bond of direction zero. -/
def mass (r : Scale) (w : Test) (e : LatticeBond) : ℝ :=
  if e.2 = 0 then r.val ^ (-(5:ℝ)/2) * w none (samplePoint r e.1) else 0

/-- The reading of a bond. -/
def term (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (v y : SpinSpace N) (r : Scale) (w : Test)
    (e : LatticeBond) (σ : SpinConfiguration N) : ℝ :=
  flow r w e * current β T e.2 e.1 σ + mass r w e * ⟪y, (σ e.1).val - v⟫_ℝ

/-- The weight of a bond. -/
def load (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (v y : SpinSpace N) (r : Scale) (w : Test)
    (e : LatticeBond) : ℝ :=
  |flow r w e| * (|β| * ‖T‖) + |mass r w e| * (‖y‖ * (1 + ‖v‖))

theorem load_nonneg (r : Scale) (w : Test) (e : LatticeBond) : 0 ≤ load β T v y r w e := by
  unfold load
  positivity

theorem abs_term_le (r : Scale) (w : Test) (e : LatticeBond) (σ : SpinConfiguration N) :
    |term β T v y r w e σ| ≤ load β T v y r w e := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Joint.abs_current_le _ _ _) (abs_nonneg _)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _))) (abs_nonneg _)
    rw [norm_eq_of_mem_sphere]

theorem continuous_term (r : Scale) (w : Test) (e : LatticeBond) :
    Continuous (term (N := N) β T v y r w e) :=
  (continuous_const.mul (Ward.continuous_current _ _)).add (continuous_const.mul
    (continuous_const.inner ((Ward.continuous_site e.1).sub continuous_const)))

theorem depends_term (r : Scale) (w : Test) (e : LatticeBond) :
    DependsOn (term (N := N) β T v y r w e) {e.1, target e} := by
  intro σ τ h
  have h1 := h e.1 (Set.mem_insert _ _)
  have h2 : σ (e.1 + Pi.single e.2 1) = τ (e.1 + Pi.single e.2 1) :=
    h (target e) (Set.mem_insert_of_mem _ rfl)
  simp only [term, current, h1, h2]

/-- The bonds whose reading does not vanish. -/
def IsActive (r : Scale) (w : Test) (e : LatticeBond) : Prop :=
  w (some e.2) (bondPoint r e.2 e.1) ≠ 0 ∨ e.2 = 0 ∧ w none (samplePoint r e.1) ≠ 0

theorem finite_site {f : RealTest} (hf : HasCompactSupport (⇑f)) (r : Scale) :
    {x : Site | f (samplePoint r x) ≠ 0}.Finite :=
  (QuantumFieldTheory.SpinField.OrderedPhase.compactSample r f hf).support.finite_toSet.subset
    fun x hx => Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by
      rwa [QuantumFieldTheory.SpinField.OrderedPhase.compactSample_apply]))

theorem finite_active (hc : Compact w) (r : Scale) : {e | IsActive r w e}.Finite := by
  refine ((Set.finite_iUnion fun i : Fin 3 =>
    (Joint.finite_bond (hc (some i)) r i).prod (Set.finite_singleton i)).union
      ((finite_site (hc none) r).prod (Set.finite_singleton 0))).subset ?_
  rintro ⟨x, i⟩ (h | ⟨h0, h⟩)
  · exact .inl (Set.mem_iUnion.mpr ⟨i, h, rfl⟩)
  · exact .inr ⟨h, h0⟩

/-- The active bonds of a compact test. -/
def activeBonds (hc : Compact w) (r : Scale) : Finset LatticeBond := (finite_active hc r).toFinset

theorem mem_activeBonds {hc : Compact w} {r : Scale} {e : LatticeBond} :
    e ∈ activeBonds hc r ↔ IsActive r w e := Set.Finite.mem_toFinset _

theorem jointField_eq_sum (hc : Compact w) (r : Scale) (σ : SpinConfiguration N) :
    jointField β T v y r w σ = ∑ e ∈ activeBonds hc r, term β T v y r w e σ := by
  classical
  simp only [term, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Joint.currentField_eq_sum (u := fun i => w (some i))
      (fun x i h => mem_activeBonds.mpr (.inl h)) σ
  · have h1 := (hasSum_atom v r σ).mapL
      (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (directionTest y (w none)))
    refine h1.tsum_eq.symm.trans ?_
    have h2 (x : Site) : r.val ^ (-(5:ℝ)/2) * w none (samplePoint r x) * ⟪y, (σ x).val - v⟫_ℝ =
        ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (directionTest y (w none))
          (QuantumFieldTheory.SpinField.OrderedPhase.atom v r σ x) := by
      refine Eq.trans ?_ (atom_apply v r σ x (directionTest y (w none))).symm
      rw [directionTest_apply, real_inner_smul_left, mul_assoc]
    simp only [← h2]
    let P := (activeBonds hc r).filter fun e => e.2 = 0
    rw [tsum_eq_sum (s := P.image Prod.fst) fun x hx => ?_]
    · rw [Finset.sum_image fun a ha b hb h => Prod.ext h
        (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm)]
      simp only [mass, ite_mul, zero_mul, P]
      rw [Finset.sum_filter]
    · by_contra h
      refine hx (Finset.mem_image.mpr ⟨(x,0), Finset.mem_filter.mpr
        ⟨mem_activeBonds.mpr (.inr ⟨rfl, fun h0 => h ?_⟩), rfl⟩, rfl⟩)
      rw [h0, mul_zero, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Window
end
