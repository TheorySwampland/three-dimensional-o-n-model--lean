module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior

/-! A separated exterior block is a genuine reflected atom.
Its lattice realization stays outside the requested enlarged ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window.Outer

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Critical.Interaction (radius)
open Model (ball)
open scoped Topology Classical RealInnerProductSpace

variable {n : ℕ} {x : Config 2 n} {ψ : RealTest} {μ : FieldLaw 2} {ε : ℝ}

open Stress.Shear.Net.Window (unitTest unit_apply)
open Annulus.Symmetry.Physical.Translation (test)

open Stress.Multiple.Expansion.Window (Block placeTest Valid window)
open Stress.Shear.Net.Window (raw place_unit)
open Equator.Rigid (normalizedKernel normalizedLaw)
variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Stress.Shear.Net.Window (reflected radial Atom interior_of_valid reflected_isometry)

theorem outward_single (R : Spacing) (F : Radial.exterior s 0 R) (a : Atom)
    (hF : (F : Radial.Ambient Q) = reflected s.regular.products Δ 0 R a) :
    Radial.outward s 0 R F = radial (normalizedKernel Q) Δ a.val :=
  Stress.Shear.Net.Packet.single (V := fun b : Atom => radial (normalizedKernel Q) Δ b.val)
    rfl (fun a b => (reflected_isometry s.regular.products s.normalized 0 R a b).symm)
    (Radial.cross_reverse s 0 R) F a hF

theorem reading (hp : Pack.Probe μ ψ) (N : ℕ) (i : Fin n → Site) (l : Fin n → Fin 2)
    (hv : Stress.Shear.Net.Window.Exterior (Block.mk n l (fun j => density Δ ψ N (i j)))) :
    ∃ (h : MemLp (magnetic ψ l i) 2 (normalizedLaw Q).toMeasure)
      (hi : h.toLp _ ∈ Radial.exterior s 0 (ball N)),
      ((ball N).val^Δ / (∫ x, ψ x))^n • Radial.outward s 0 (ball N) ⟨_,hi⟩ =
        radial (normalizedKernel Q) Δ ((Block.mk n l (fun j => density Δ ψ N (i j))).invert Δ) := by
  let c := (ball N).val^Δ / (∫ x, ψ x)
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos (ball N).property _) (integral_pos hp)
  let a : Block := ⟨n,l,fun j => density Δ ψ N (i j)⟩
  let z : Atom := ⟨a.invert Δ,interior_of_valid (hv.valid Δ)⟩
  have h := mem s ψ i l
  have he : c^n • h.toLp _ = reflected s.regular.products Δ 0 (ball N) z := by
    change c^n • h.toLp _ = raw _ (((a.invert Δ).invert Δ).place Δ (ball N) 0)
    rw [Block.invert_twice (show a.good from hv.good) Δ]
    exact scaled_word s ψ N i l h
  have hm : c^n • h.toLp _ ∈ Radial.exterior s 0 (ball N) := by
    rw [he,Radial.exterior,Current.Lattice.Unique.outerSpace]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self z))
  have hi : h.toLp _ ∈ Radial.exterior s 0 (ball N) := by
    have hu := (Radial.exterior s 0 (ball N)).smul_mem (c^n)⁻¹ hm
    rwa [inv_smul_smul₀ (pow_pos hc n).ne'] at hu
  refine ⟨h,hi,?_⟩
  have hx := outward_single s (ball N) (c^n • ⟨_,hi⟩) z he
  rw [map_smul] at hx
  exact hx

theorem grid_distant (hx : ∀ j, 2 < radius (x j)) :
    ∀ᶠ N in atTop, distant (ball N) (Finset.univ.image (grid N ∘ x)) := by
  have ht : ∀ᶠ N in atTop, ∀ j, 2 < radius (center N (grid N (x j))) :=
    eventually_all.mpr fun j =>
      ((Geometry.continuous_radius.tendsto (x j)).comp (grid_limit (x j))).eventually_const_lt
        (hx j)
  filter_upwards [ht] with N hN
  have hr : 0 < (ball N).val := (ball N).property
  have hm (i : Site) (hi : i ∈ Finset.univ.image (grid N ∘ x)) :
      (ball N).val+2 ≤ radius (embed i) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    have hu := mul_lt_mul_of_pos_left (hN j) hr
    rw [center,Geometry.interaction_radius,Geometry.radius_smul (inv_nonneg.mpr hr.le),
      mul_inv_cancel_left₀ hr.ne'] at hu
    refine le_trans ?_ hu.le
    change 2*((N:ℝ)+1)+2 ≤ 2*((N:ℝ)+1)*2
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨fun h => ?_,hm⟩
  have h' := hm 0 h
  simp [embed,radius] at h'
  linarith only [hr,h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window.Outer
end
