module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Primary

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The on-lattice projections select the same angular sector in the
radial Hilbert space, including the two internal signs. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.ContactGrid
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {X : Observable} {c : Part} {Q : Tensor} {k : ℝ}

open Fixed.Construction.Response (mesh mesh_vanishing)

variable {G F : ScalarStressKernel 2 (Fin 2)} {Δ p t : ℝ} {x : Space G Δ}
    {n : ℕ → ℕ} {Z : Gap.Local c n} {y : Config 2 m}

private theorem centered_outer (a : Word) :
    Function.Injective (Gap.withCenter a.outer) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨i,h⟩ => exterior_ne a.outside i h,a.outer_distinct⟩

theorem internal_of_local (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) : Internal x := by
  intro a ha
  rw [(represents_iff one_pos x).mp hv.unit,reading,one_smul,
    local_unbalanced hv hc hν hn hz ha (centered_outer a),zero_div]

private theorem Character.state (hχ : Character c Q k)
    (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) (hQ : Q.transpose * Q = 1) (a : Word) :
    ⟪x,Radial.state G Δ a.label (Q.mulVec ∘ a.point)⟫_ℝ = k * ⟪x,vector G Δ a⟫_ℝ := by
  let b := (a.good.spatial hQ).word a.label
  have he : b.outer = Q.mulVec ∘ a.outer := funext fun i => inv_spatial hQ _
  have hs : b.scale Δ = a.scale Δ :=
    Finset.prod_congr rfl fun i _ =>
      congrArg (fun r : ℝ => r^(2*Δ)) (Geometry.radius_mulVec hQ (a.point i))
  have hv' := (represents_iff one_pos x).mp hv.unit
  have hb := hv' b
  rw [vector_eq_state] at hb
  change ⟪x,Radial.state G Δ b.label b.point⟫_ℝ = _
  rw [hb,hv' a,reading,reading,one_smul,one_smul,he,hs]
  change Gap.target F c a.label (Q.mulVec ∘ a.outer) /
    (1^(-(a.length:ℝ)*Δ) * a.scale Δ) = _
  rw [hχ.target hv hc hν hn hz hQ _ (centered_outer a),mul_div_assoc]

theorem even_of_local (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) : SpatialEven x := by
  intro a
  have he := (character_inversion c).state hv hc hν hn hz (by simp) a
  have hn' : (-1:Tensor).mulVec ∘ a.point = -a.point := by
    funext i
    simp [Matrix.neg_mulVec,Matrix.one_mulVec]
  rw [one_mul,hn'] at he
  rw [vector_eq_state]
  exact he

theorem turn_of_local {i j : Fin 3} (hij : i ≠ j) (hχ : Character c (planeFrame i j t) k)
    (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) : turn G Δ i j (-t) x = k • x := by
  apply inner_vector_ext
  intro a
  rw [turn_adjoint hc hij,neg_neg,real_inner_smul_left,turn,vector_eq_state,
    spatial_state hc (plane_orthogonal hij t) a.label a.good]
  rw [hχ.state hv hc hν hn hz (plane_orthogonal hij t),vector_eq_state]

open Real

structure Sector (c : Part) (x : Space G Δ) : Prop where
  internal : Internal x
  even : SpatialEven x
  quarter : Quarter x
  left : turn G Δ 0 2 (-π) x = halfSign c • x
  right : turn G Δ 1 2 (-π) x = halfSign c • x

theorem sector_of_local (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) : Sector c x := by
  refine ⟨internal_of_local hv hc hν hn hz,even_of_local hv hc hν hn hz,?_,
    turn_of_local (by decide) (character_halfLeft c) hv hc hν hn hz,
    turn_of_local (by decide) (character_halfRight c) hv hc hν hn hz⟩
  unfold Quarter
  rw [turn_of_local (by decide) (character_quarter c) hv hc hν hn hz,neg_one_smul]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
