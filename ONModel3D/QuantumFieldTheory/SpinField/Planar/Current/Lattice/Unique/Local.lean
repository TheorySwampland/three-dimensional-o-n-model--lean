module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result

/-!
# Local representatives of a vector of definite energy

The projection of finitely many magnetic windows onto a finite energy band
is the given vector. Contracting the windows inside the ball suppresses all
higher energies. The result is an ordinary square-integrable function of
the field near the center which reproduces every pairing outside the ball,
up to an error of arbitrarily high order in the contraction.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Multiple.Expansion (Mode)
open Stress.Multiple.Expansion.Window (Table width placeTest_comp placed_window representative)
open Stress.Insertion.Radial (Band flow boundedOrbit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {d p : ℝ} {v : Magnetic K Δ}


theorem place_norm (hm : HasProducts μ) (hc : ConformalLaw μ Δ) {a : Block} (ha : a.compact)
    (r : Spacing) (x : Point 2) : ‖raw hm (a.place Δ r x)‖ = ‖raw hm a‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, Window.place_inner hm hc ha ha]

theorem place_twice (Δ : ℝ) (a : Block) (r t : Spacing) (x : Point 2) :
    (a.place Δ t 0).place Δ r x = a.place Δ (width r t) x := by
  have he : Stress.Multiple.Expansion.Window.placeTest Δ r x ∘
      Stress.Multiple.Expansion.Window.placeTest Δ t 0 =
        ⇑(Stress.Multiple.Expansion.Window.placeTest Δ (width r t) x) := by
    funext f
    simpa only [Function.comp_apply, smul_zero, zero_add] using placeTest_comp Δ r t 0 x f
  simp only [Block.place, Block.map, ← Function.comp_assoc, he]

/-- A finite combination of products placed at one center. -/
@[expose] def packet (hm : HasProducts μ) (Δ : ℝ) {N : ℕ} (b : Fin N → Block) (c : Fin N → ℝ)
    (r : Spacing) (x : Point 2) : Space μ :=
  ∑ i, c i • raw hm ((b i).place Δ r x)

/-- One constant serves all centers, all radii and all contractions. -/
theorem exists_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hm : HasProducts μ)
    (hv : Mode (magneticExtension K) Δ d v) (hp : 0 ≤ p) :
    ∃ (N : ℕ) (b : Fin N → Block) (c : Fin N → ℝ) (C : ℝ), 0 < C ∧ (∀ i, (b i).compact) ∧
      ∀ (x : Point 2) (r t : Spacing), t.val ≤ 1 →
        packet hm Δ b c (width r t) x ∈ localSpace μ x (width r t).val ∧
        ‖packet hm Δ b c (width r t) x‖ ≤ C ∧
        ∀ F : outerSpace hm Δ x r,
          |t.val ^ (-d) * ⟪packet hm Δ b c (width r t) x,(F : Space μ)⟫ -
            ⟪v,image K hm Δ x r F⟫| ≤ C * t.val ^ (p - d) * ‖F‖ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  obtain ⟨N, a, c, hw⟩ := representative hc
    (Stress.Fixed.Construction.Visible.Volume.finite hν hS h ht p) v
  let w := ∑ i, c i • (a i).vector (magneticExtension K) Δ
  let A : ℝ := ∑ i, |c i| * ‖raw hm (a i).block‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨N, fun i => (a i).block, c, A + ‖w - v‖ + 1, by positivity, fun i => (a i).compact,
    fun x r t ht' => ?_⟩
  have ht₀ : 0 < t.val := t.property
  have hvalid (i) : ((a i).block.place Δ t 0).valid :=
    (Table.ofWords_valid a c).origin Δ ht' i
  let Q := ∑ i, c i • raw hm ((a i).block.place Δ (width r t) x)
  have hQ : Q ∈ localSpace μ x (width r t).val := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [total hν hS h hm x (width r t)]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨⟨(a i).block, Window.interior_of_valid (a i).valid⟩, rfl⟩)
  refine ⟨hQ, ?_, fun F => ?_⟩
  · change ‖Q‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (show A ≤ _ by linarith only [norm_nonneg (w - v)]))
    rw [norm_smul, Real.norm_eq_abs, place_norm hm h.covariance (a i).compact]
  have hmem (i) : raw hm (((a i).block.place Δ t 0).place Δ r x) ∈ localSpace μ x r.val := by
    rw [total hν hS h hm x r]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨⟨_, Window.interior_of_valid (hvalid i)⟩, rfl⟩)
  let q (i) : localSpace μ x r.val := ⟨_, hmem i⟩
  let Q' : localSpace μ x r.val := ∑ i, c i • q i
  have hQ' : (Q' : Space μ) = Q := by
    simp only [Q', Q, q, Submodule.coe_sum, Submodule.coe_smul, place_twice]
  have hflow : contraction hν hS h hm x r Q' = flow (magneticExtension K) Δ t.val w := by
    simp only [Q', w, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
    rw [Window.contraction_atom hν hS h hm x r (q i) (Window.interior_of_valid (hvalid i)) rfl,
      Window.radial_eq hc (hvalid i)]
    exact placed_window hc hb ht' (a i).l (a i).valid
  have he : ⟪(t.val ^ (-d) • Q : Space μ),(F : Space μ)⟫ - ⟪v,image K hm Δ x r F⟫ =
      ⟪t.val ^ (-d) • flow (magneticExtension K) Δ t.val w - v,image K hm Δ x r F⟫ := by
    rw [real_inner_smul_left, ← hQ', inner_image hν hS h hm x r Q' F, hflow, inner_sub_left,
      real_inner_smul_left]
  change |t.val ^ (-d) * ⟪Q,(F : Space μ)⟫ - _| ≤ _
  rw [← real_inner_smul_left, he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have herr := Stress.Multiple.Expansion.Window.error hc hb ⟨ht₀, ht'⟩ hp hv hw
  have hpow : 0 ≤ t.val ^ (p - d) := Real.rpow_nonneg ht₀.le _
  calc
    _ ≤ (t.val ^ (p - d) * ‖w - v‖) * ‖F‖ :=
      mul_le_mul herr (image_norm hν hS h hm x r F) (norm_nonneg _)
        (mul_nonneg hpow (norm_nonneg _))
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [hA]) hpow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
