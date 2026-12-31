module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Envelope

/-! Pass compact bounds on the scalar densities to the radial point states. All reflected configurations remain uniformly off the diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter QFTInfra.CFT
open Stress.Geometry
open Insertion.Radial (Good state size size_pos inv_continuousAt inner_state pairing spin)
open scoped Topology

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {n : ℕ} {S : Set (Config 2 n)}

/-- Bounds for each fixed order away from coincidences. -/
def KernelBound (l : Filter I) (k : I → Kernel 2) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin 2) (S : Set (Config 2 n)), IsCompact S →
    (∀ y ∈ S, Function.Injective y) →
    ∃ C : ℝ, ∀ᶠ i in l, ∀ y ∈ S, ‖k i n a y‖ ≤ C

def double (x : Config 2 n) : Config 2 (n+n) := Fin.append (inversion ∘ x) x

theorem double_continuous (h : ∀ x ∈ S, Good x) : ContinuousOn double S := by
  have hv (j : Fin n) : ContinuousOn (fun y : Config 2 n => inversion (y j)) S :=
    fun y hy => ((inv_continuousAt ((h y hy).2.1 j)).comp (f := fun v : Config 2 n => v j)
      (continuous_apply j).continuousAt).continuousWithinAt
  apply continuousOn_pi.mpr
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [double,Fin.append_left,Function.comp_apply] using hv i
  | right i => simpa only [double,Fin.append_right] using
      (continuous_apply i).continuousOn (s := S)

theorem size_bound (hd : Tendsto δ l (𝓝 Δ)) (hs : IsCompact S) (h : ∀ x ∈ S, Good x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ y ∈ S, ‖(size (δ i) y)⁻¹‖ ≤ C := by
  let A := Set.Icc (Δ-1) (Δ+1)
  have hc : ContinuousOn (fun p : ℝ × Config 2 n => (size p.1 p.2)⁻¹) (A ×ˢ S) := by
    refine ContinuousOn.inv₀ ?_ (fun p hp => (size_pos p.1 (h p.2 hp.2)).ne')
    refine continuousOn_finsetProd _ fun j _ => ?_
    exact (continuous_radius.comp ((continuous_apply j).comp continuous_snd)).continuousOn.rpow
      (continuous_const.mul continuous_fst).continuousOn
      (fun p hp => Or.inl (radius_pos ((h _ hp.2).2.1 j)).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hc
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  filter_upwards [hd.eventually (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))] with i hi y hy
  exact (hC (δ i,y) ⟨hi,hy⟩).trans (le_max_right _ _)

theorem compact_of_kernel (hd : Tendsto δ l (𝓝 Δ))
    (hi : ∀ᶠ i in l, (magneticExtension (k i)).IsConformal (fun _ => δ i))
    (hb : KernelBound l k) : CompactBound l k δ := by
  intro n a S hs h
  have hj : ∀ z ∈ double '' S, Function.Injective z := by
    rintro _ ⟨y,hy,rfl⟩
    exact ((h _ hy).word a).joint_distinct ((h _ hy).word a)
  obtain ⟨C,hC,hc⟩ := size_bound hd hs h
  obtain ⟨D,he⟩ := hb (n+n) (Fin.append a a) _ (hs.image_of_continuousOn
    (double_continuous h)) hj
  refine ⟨Real.sqrt (C*D),Real.sqrt_nonneg _,?_⟩
  filter_upwards [hi,hc,he] with i hi' hc' he' y hy
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,inner_state hi' a (h y hy) a (h y hy),Insertion.Radial.pairing,spin,
    magneticExtension_spin]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hc' y hy) (he' _ ⟨y,hy,rfl⟩) (abs_nonneg _) hC

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
