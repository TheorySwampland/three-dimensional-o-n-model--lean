module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purity

/-! For a lower cluster it suffices that its actual projection can
be approximated by physical vectors. Neither the approximating vector
nor a strong limit of the cluster needs to be selected in advance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Space wave)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Detection.Positive.Transfer (plane)
open Detection.Mixing (PositivePlane Order Projection borel_wave)
open Stiffness.Markov (upper lower)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Stress.Fixed (prediction IsBoundedObservable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p u Q}
    {P : Fiber} {l : Filter ι} {C : PhysicalFrame P l} {W : ι → Reading}
    {V X : ι → Space} {Ω : P.E} {r d : ι → ℕ} {B : ℝ}

theorem evaluates (hz : Projection C V 0) (hv : ∀ i, ‖V i‖ ≤ 1)
    (ha : Detection.Mixing.Approximable C X) :
    Tendsto (fun i => ⟪V i,X i⟫_ℝ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨x,hx⟩ := ha _ (half_pos hε)
  have ht := hz x
  rw [inner_zero_left] at ht
  filter_upwards [hx,(Metric.tendsto_nhds.mp ht _ (half_pos hε))] with i hi hj
  refine (dist_triangle _ ⟪V i,C.lift i x⟫_ℝ _).trans_lt ?_
  refine (add_lt_add_of_le_of_lt ?_ hj).trans_eq (add_halves ε)
  rw [Real.dist_eq,← inner_sub_right]
  refine (abs_real_inner_le_norm ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans ?_)
  rwa [← dist_eq_norm]

variable [CompleteSpace P.E]

theorem MagneticSpan.positive (hd : MagneticSpan h j C) (hS : IsRawField S)
    (hc : PositivePlane C) (ho : ∀ χ, Order P χ)
    (hΩ : Ω ∈ P.magnetic) (ha : Represents C (fun _ _ => 1) Ω)
    (hw : ∀ i, TestBound (W i) 1) (hs : ∀ᶠ i in l, DependsOn (W i) (upper 2 0))
    (hz : WeakZero h l j W) (hl : Detection.Mixing.Local C r d)
    (hr : ∀ᶠ i in l, r i ≤ d i) (hb : 0 < B) {Z : ι → Wall.Observable}
    (hZ : ∀ᶠ i in l, DependsOn (Z i) (box (r i) : Set Site) ∧
      (∀ σ, 0 ≤ Z i σ) ∧ prediction (Z i) (r i) ≤ B) :
    Tendsto (fun i => ∫ σ, behind (d i) (Z i) σ * W i σ ∂vacuum) l (𝓝 0) := by
  choose V hV hv using fun i => angular (hw i)
  have h₁ : ∀ i, ∀ᵐ σ ∂vacuum, |V i σ| ≤ 1 :=
    fun i => (hv i).mono fun σ h' => by rw [h']; exact (hw i).2 σ
  have h₂ := physical_zero hc ho hΩ ha hV h₁
    (fun _ hx => hd.limit hS hw hs hz (fun i => ⟨hV i,hv i⟩) hx)
  refine (evaluates h₂ hV (hl Z B hb hZ)).congr' ?_
  filter_upwards [hs,hr,hZ] with i hi hj hk
  have hb' := IsBoundedObservable.of_continuous (Z i).continuous
  have hZ' := behind_bounded hb' (d i)
  have h' : DependsOn (behind (d i) (Z i)) (lower 2 0) := by
    apply (behind_local hk.1 (d i)).mono
    intro x hx
    change x 2 ≤ (r i:ℤ) - d i at hx
    change x 2 ≤ 0
    omega
  have ha' := behind_ae hb' (d i)
  rw [borel_wave] at ha'
  exact (angular_pair (hw i) hi hZ'.1 (hZ'.integrable Detection.Positive.Transfer.law)
    h' (hv i) ha').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
