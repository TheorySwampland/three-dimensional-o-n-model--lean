module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Dilation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Wick comparison bounds the entire small-radius orbit of each magnetic
configuration. Its reflected norm is the same majorant as for the stress
point split, with the outside word obtained by inverting the initial points. -/

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ} {n : ℕ}
    {x y : Config 2 n}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

def scaled (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (x : Config 2 n) (t : ℝ) : Space G Δ := energy Δ n t • state G Δ l (t • x)

@[simp] theorem scaled_one (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2) (x : Config 2 n) : scaled G Δ l x 1 = state G Δ l x := by
  simp [scaled]

theorem scaled_inner (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (r : Fin n → Fin 2) (hy : Good y)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 < s) (hs' : s ≤ 1) :
    ⟪scaled G Δ l x t, scaled G Δ r y s⟫_ℝ =
      ⟪scaled G Δ l x 1, scaled G Δ r y (t*s)⟫_ℝ := by
  rw [scaled_one, scaled, scaled, scaled, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, inner_shrink hc l hx r (hy.shrink hs hs') ht ht', smul_smul,
    energy_mul Δ n ht hs, mul_assoc]

theorem majorant_state (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    majorant G Δ l y = size Δ (inversion ∘ y)^2 * ‖state G Δ l (inversion ∘ y)‖^2 := by
  have hv : Good (inversion ∘ y) := (external l hy hd).good
  rw [← real_inner_self_eq_norm_sq, inner_state hc l hv l hv,
    majorant_eq G Δ l hy hd]
  rfl

theorem state_exterior (hx : Good x) (ht : 0 < t) (ht' : t ≤ 1/2) (i : Fin n) :
    2 ≤ t⁻¹ * radius ((inversion ∘ x) i - (0:Point 2)) := by
  rw [sub_zero, Function.comp_apply, inv_radius (hx.2.1 i)]
  have hs := (one_lt_inv₀ (radius_pos (hx.2.1 i))).mpr (hx.2.2 i)
  refine le_trans ?_ (le_mul_of_one_le_right (inv_nonneg.mpr ht.le) hs.le)
  rw [le_inv_comm₀ (by norm_num) ht]
  simpa only [one_div] using ht'

theorem invert_magnify (ht : 0 < t) (x : Config 2 n) :
    inversion ∘ magnify t⁻¹ (0, inversion ∘ x) = t • x := by
  funext i
  simp only [magnify, Function.comp_apply, sub_zero, inv_scale (inv_pos.mpr ht), inv_inv,
    inv_twice, Pi.smul_apply]

theorem scaled_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ F W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (hx : Good x)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    ‖scaled G Δ l x t‖ ≤
      |Wick.count n * orderedWeight Δ 0 (inversion ∘ x)| / size Δ x := by
  have hi := inv_injective.comp hx.1
  have hd := state_exterior hx ht ht'
  have he := Wick.majorant_le hν hS h hG (inv_pos.mpr ht) 0 l _ hi hd
  have hu : Function.Injective (magnify t⁻¹ (0,inversion ∘ x)) :=
    magnify_injective (inv_pos.mpr ht) hi
  rw [majorant_state hc l hu (Wick.exterior (inv_pos.mpr ht) hd), invert_magnify ht,
    size_scale Δ ht] at he
  rw [le_div_iff₀ (size_pos Δ hx)]
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [sq_abs]
  refine le_trans (le_of_eq ?_) he
  rw [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (energy_pos Δ n ht)]
  have hv : (t⁻¹ ^ Δ)^n = (energy Δ n t)⁻¹ := by
    rw [energy, Real.inv_rpow ht.le, inv_pow]
  rw [hv]
  have hn := (energy_pos Δ n ht).ne'
  field_simp

def BoundedOrbit (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Good x → ∃ C,
    ∀ t : ℝ, 0 < t → t ≤ 1 → ‖scaled G Δ l x t‖ ≤ C

theorem scaled_continuous (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (ht : 0 < t) (ht' : t ≤ 1) :
    ContinuousAt (scaled G Δ l x) t := by
  have he : ContinuousAt (energy Δ n) t :=
    (continuousAt_id.rpow_const (Or.inl ht.ne')).pow _
  exact he.smul ((state_smooth hc l (hx.shrink ht ht')).continuousAt.comp
    (f := fun u : ℝ => u • x) (continuousAt_id.smul continuousAt_const))

theorem boundedOrbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ F W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ)) : BoundedOrbit G Δ := by
  intro m l y hy
  have hs : ContinuousOn (scaled G Δ l y) (Set.Icc (1/2) 1) :=
    fun _ ht => (scaled_continuous hc l hy ((by norm_num : (0:ℝ) < 1/2).trans_le
      ht.1) ht.2).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs

  refine ⟨max C (|Wick.count m * orderedWeight Δ 0 (inversion ∘ y)| / size Δ y),
    fun t ht ht' => ?_⟩
  rcases le_total t (1/2) with hu | hu
  · exact (scaled_small hν hS h hG hc l hy ht hu).trans (le_max_right _ _)
  exact (hC t ⟨hu,ht'⟩).trans (le_max_left _ _)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
