module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Uniform

/-! # Recovering the special conformal integral from a projected estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Visitor

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

variable {r : ℝ}

theorem regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G) (B : ℝ) :
    Visitor.Regular (Visitor.mixed G c Δ B) where
  linear l _ _ hi := Compact.active_linear hν hS h ht hn hd hG B l hi
  analytic l _ hA _ _ hi := Compact.active_analytic hν hS h ht hn hd hG hA B l hi
  zero l x y := Compact.active_zero G c Δ B l x y
  trace l x y _ := Compact.active_trace G c Δ B l x y

theorem wave_continuous (hR : Visitor.Regular (Visitor.mixed G c Δ B))
    (l : Fin m → Fin 2) (a : Fin 3) (hr : Far y r) :
    ContinuousOn (wave G c Δ B l y a r) unitShell := by
  have hA : Continuous (strain (pulse a)) :=
    continuous_matrix (strain_isWindow (pulse_compact a)).continuous_entry
  have hx : Continuous (fun u : Point 2 => r • u) := by fun_prop
  intro u hu
  exact hR.tendsto l (hA.continuousWithinAt) (hx.continuousWithinAt)
    tendsto_const_nhds (.of_forall fun _ => strain_symm ..) (strain_symm ..) (hr u hu)

theorem average_bound {f : Point 2 → ℝ} (hf : ContinuousOn f unitShell)
    {D : ℝ} (hb : ∀ u ∈ unitShell, |∑ s : Signs, f (flip s u)| ≤ D) :
    |∫ u in unitShell, f u| ≤ D * volume.real unitShell := by
  have hi (s : Signs) : IntegrableOn (fun u => f (flip s u)) unitShell :=
    (hf.comp (flip s).continuous.continuousOn (fun u hu =>
      show u ∈ flip s ⁻¹' unitShell by rwa [flip_shell])).integrableOn_compact compact_unitShell
  have hsum : (∫ u in unitShell, ∑ s : Signs, f (flip s u)) =
      (Fintype.card Signs : ℝ) * ∫ u in unitShell, f u := by
    rw [integral_finsetSum _ (fun s _ => hi s)]
    simp only [flip_integral,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h := norm_setIntegral_le_of_norm_le_const
    (f := fun u => ∑ s : Signs, f (flip s u)) (μ := volume) compact_unitShell.measure_lt_top
      (fun u hu => by rw [Real.norm_eq_abs]; exact hb u hu)
  rw [hsum,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (show 1 ≤ Fintype.card Signs from Fintype.card_pos))).trans h

theorem field_wave (hR : Visitor.Regular (Visitor.mixed G c Δ B))
    (b : Point 2) (l : Fin m → Fin 2) (hr : Far y r) :
    (∫ u in unitShell, Compact.active G c Δ B (strain (field b) u) l (r • u) y) =
      ∑ a, b a * ∫ u in unitShell, wave G c Δ B l y a r u := by
  have hlin (u : Point 2) (hu : u ∈ unitShell) :
      Compact.active G c Δ B (strain (field b) u) l (r • u) y =
        ∑ a, b a * wave G c Δ B l y a r u := by
    obtain ⟨L,hL⟩ := hR.linear l _ _ (hr u hu)
    change Visitor.mixed G c Δ B m (strain (field b) u) l (r • u) y =
      ∑ a, b a * Visitor.mixed G c Δ B m (strain (pulse a) u) l (r • u) y
    have he : strain (field b) u = ∑ a, b a • strain (pulse a) u := by
      ext j k
      simp only [field_strain,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp_rw [hL _ (strain_symm _ _)]
    rw [he,map_sum]
    simp only [map_smul,smul_eq_mul]
  rw [setIntegral_congr_fun compact_unitShell.measurableSet hlin,
    integral_finsetSum _ (fun a _ =>
      ((wave_continuous hR l a hr).integrableOn_compact compact_unitShell).const_mul (b a))]
  simp only [integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
