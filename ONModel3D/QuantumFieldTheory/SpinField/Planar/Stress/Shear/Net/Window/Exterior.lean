module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Exterior

/-! Read a separated exterior block against the radial image of any
ordinary local observable. Its Kelvin transform is a valid interior
packet, so it may be integrated without a cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic)
open Insertion.Radial (state)
open Stress.Geometry

variable {a b : Block}

open Multiple.Expansion.Window (kelvin kelvin_acts)
open Shear.Positive (outside)

structure Exterior (a : Block) : Prop where
  compact : a.compact
  outer : ∀ i, ∀ y ∈ tsupport ⇑(a.f i), 1 < radius y
  separate : Pairwise fun i j => Disjoint (tsupport ⇑(a.f i)) (tsupport ⇑(a.f j))

theorem Exterior.good (ha : Exterior a) : a.good := by
  refine fun i => ⟨ha.compact i, ?_⟩
  intro h
  have he := ha.outer i 0 h
  norm_num [radius] at he

theorem Exterior.valid (ha : Exterior a) (Δ : ℝ) : (a.invert Δ).valid := by
  refine ⟨(ha.good.invert Δ).compact, ?_, ?_⟩
  · intro i y hy
    obtain ⟨u,hu,rfl⟩ := (kelvin_acts Δ).support (ha.good i) hy
    have hn := (ha.good i).nonzero hu
    refine ⟨Insertion.Radial.inv_ne hn, ?_⟩
    change radius (inversion u) < 1
    rw [Insertion.Radial.inv_radius hn]
    exact inv_lt_one_of_one_lt₀ (ha.outer i u hu)
  · intro i j hij
    exact (Set.disjoint_image_of_injective UniqueCFT.Kelvin.inv_bijective.1
      (ha.separate hij)).mono ((kelvin_acts Δ).support (ha.good i))
        ((kelvin_acts Δ).support (ha.good j))

theorem exterior_inner (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (V : Magnetic K Δ) (ha : Exterior a) :
    ⟪V,radial K Δ (a.invert Δ)⟫ =
      ∫ y : Config 2 a.n, mass a.f y * ⟪V,outside K Δ a.l y⟫ := by
  rw [radial_eq hc (ha.valid Δ), Multiple.Expansion.Window.inner_window hc _ (ha.valid Δ)]
  symm
  apply Packet.Pull.integral
  unfold Packet.Pull
  filter_upwards [Packet.ae_away a.n] with y hy
  have he := invert_mass Δ ha.good hy
  have hu : (∏ i, radius (inversion (y i)) ^ (2*Δ)) =
      (∏ i, radius (y i) ^ (2*Δ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Insertion.Radial.inv_radius (hy i), Real.inv_rpow (radius_pos (hy i)).le]
  change mass a.f y * ⟪V,outside K Δ a.l y⟫ =
    _ * (mass (kelvin Δ ∘ a.f) (UniqueCFT.Kelvin.positions y) *
      ⟪V,state (magneticExtension K) Δ a.l (inversion ∘ y)⟫)
  rw [outside, real_inner_smul_right, hu, ← mul_assoc |(UniqueCFT.Kelvin.differential y).det|, he]
  ring

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem exterior_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (x : Point 2) (r : Spacing) (P : localSpace μ x r.val) (ha : Exterior a) :
    ⟪(P : Space μ),raw hm (a.place Δ r x)⟫ =
      ∫ y : Config 2 a.n, mass a.f y *
        ⟪contraction hν hS h hm x r P,outside K Δ a.l y⟫ := by
  have he := contraction_inner hν hS h hm x r P (interior_of_valid (ha.valid Δ))
  rw [Block.invert_twice ha.good Δ] at he
  exact he.trans (exterior_inner (magneticExtension_conformal hν hS h) _ ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end
