module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Flip

/-! Coordinate half-turns intertwine the cosine actions. Rotating
the points preserves the radial weights, and the projection onto
the closed sheet span commutes with the involution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg (half pair_lt)
open Thermal.Dose

theorem half_radius (i : Fin 3) (x : Point 2) : radius (half i x) = radius x := by
  rw [half,← plane_mulVec,radius_mulVec (plane_orthogonal (pair_lt i).ne _)]

def Sheet.turn (a : Sheet) (i : Fin 3) : Sheet :=
  ⟨a.n,a.q,half i ∘ a.z,a.good.plane (pair_lt i).ne _⟩

def Slice.turn (P : Slice s) (i : Fin 3) : Slice s where
  toSheet := P.toSheet.turn i
  pos := P.pos
  small := P.small
  lower j := (P.lower j).trans_eq (half_radius i _).symm
  upper j := (half_radius i _).trans_le (P.upper j)

theorem Sheet.flip_value (a : Sheet) (g : Geometry K Δ) (i : Fin 3) :
    Leg.flip K Δ i (a.value K Δ) = (a.turn i).value K Δ := by
  have hm : (a.turn i).mass Δ = a.mass Δ := by
    simp only [Sheet.mass,Sheet.turn,Function.comp_apply,Buffer.mass,half_radius]
    rfl
  rw [Sheet.value_eq,Sheet.value_eq,hm,map_smul]
  congr 1
  rw [cosine,cosine,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,Leg.flip,turn_state g.conformal (pair_lt i).ne _ _ a.good]
  rfl

theorem Slice.turn_push (P : Slice s) (a : Sheet) (i : Fin 3) :
    (P.push a).turn i = (P.turn i).push (a.turn i) := by
  have hz : half i ∘ Fin.append P.z (s • a.z) =
      Fin.append (half i ∘ P.z) (s • (half i ∘ a.z)) := by
    funext j
    cases j using Fin.addCases with
    | left j => simp
    | right j =>
      simp only [Function.comp_apply,Fin.append_right,Pi.smul_apply]
      rw [half,← plane_mulVec,Matrix.mulVec_smul,plane_mulVec]
  simp only [Slice.push,Slice.turn,Sheet.turn,hz]
  rfl

theorem flip_region (g : Geometry K Δ) (i : Fin 3) {x : Magnetic K Δ} (hx : x ∈ region K Δ) :
    Leg.flip K Δ i x ∈ region K Δ := by
  have h : region K Δ ≤ (region K Δ).comap (Leg.flip K Δ i).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (Leg.flip K Δ i).continuous)
    rintro _ ⟨a,rfl⟩
    change Leg.flip K Δ i (a.value K Δ) ∈ region K Δ
    rw [a.flip_value g]
    exact value_mem _ _ _
  exact h hx

theorem flip_projection (g : Geometry K Δ) (i : Fin 3) (x : Magnetic K Δ) :
    (region K Δ).starProjection (Leg.flip K Δ i x) = Leg.flip K Δ i ((region K Δ).starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (flip_region g i (Submodule.starProjection_apply_mem _ _))
  intro y hy
  rw [← map_sub,← g.flip_inner i,g.flip_twice]
  exact Submodule.starProjection_inner_eq_zero _ _ (flip_region g i hy)

theorem Action.flip_map {P : Slice s} (A : Action K Δ P) (g : Geometry K Δ) (i : Fin 3)
    (B : Action K Δ (P.turn i)) (v : Magnetic K Δ) :
    Leg.flip K Δ i (A.map v) = B.map (Leg.flip K Δ i v) := by
  have h : Set.EqOn ((Leg.flip K Δ i).comp A.map) (B.map.comp (Leg.flip K Δ i))
      (Set.range fun a : Sheet => a.value K Δ) := by
    rintro _ ⟨a,rfl⟩
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,A.acts,map_smul,map_add,
      Sheet.flip_value _ g,Sheet.flip_value _ g,Sheet.flip_value _ g,B.acts,
      Slice.turn_push,Slice.turn_push]
    rfl
  rw [← A.restrict v,← B.restrict (Leg.flip K Δ i v),flip_projection g]
  exact ContinuousLinearMap.eqOn_closure_span h (Submodule.starProjection_apply_mem (region K Δ) v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
