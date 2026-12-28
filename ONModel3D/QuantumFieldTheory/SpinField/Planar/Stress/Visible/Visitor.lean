module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Bridge

/-!
# A single active stress for the visibility estimate

The only zero-width stress input is the one-step Ward and contraction
identity. All other insertions stay at positive width until their turn.
The point and reflection estimates are consequences of the original
lattice predictions on the same local sequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B R : ℝ}

theorem sampled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (B : ℝ) (k : ℕ) : Sampled ν z p (split G c Δ B) k := by
  obtain ⟨E,_,hfits⟩ := fits_width hν hS h ht B hn
  obtain ⟨D,hD,hA⟩ := polarization_bound
  obtain ⟨C,hC,hc⟩ := common_cost hd D E k
  refine ⟨C,1,hC,one_pos,?_⟩
  intro ρ hρ hρ' bs hbs
  subst k
  let r := width bs.length ρ
  have hr : 0 < r := width_pos _ hρ
  obtain ⟨η,hη,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsGT hr) (hfits r hr))
  filter_upwards [small_width (r := fun _ : Fin bs.length => η) (fun _ => hη)] with w hw
  have hw' (i : Fin bs.length) : w i ∈ Set.Ioo 0 r := (he (hw i)).1
  constructor
  · intro u hu
    exact tested_split hG hn hρ hu hw' (fun i => (he (hw i)).2) hD (hA bs u)
      (hc ρ hρ hρ').1 (hc ρ hρ hρ').2
  · intro a
    exact split_continuous hG hρ hw' a.label (plane_exterior hρ a)

theorem sphere_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hp : 0 ≤ p) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hw : Single Δ R (reading G c) (split G c Δ B)) :
    SphereBound (magneticExtension K) G Δ p c :=
  hw.sphere_bound (fun k _ => sampled hν hS h ht hn hd hG B k) hν hS h ht hn hp hd hG

/-- The complete family of coordinate actions vanishes above the degree. -/
theorem actions_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hw : Single Δ R (reading G c) (split G c Δ B))
    (bs : List (Point 2)) (hk : p < bs.length) {m : ℕ} (l : Fin m → Fin 2)
    {y : Config 2 m} (hy : Function.Injective (withCenter y)) :
    actions Δ bs (target G c l) y = 0 := by
  obtain ⟨D,hD,hc⟩ := Compact.productControl hν ht
  exact hw.actions_zero bs (sampled hν hS h ht hn hd hG B _) hc hD
    (spin_of_twist hν hS h ht) hk l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
