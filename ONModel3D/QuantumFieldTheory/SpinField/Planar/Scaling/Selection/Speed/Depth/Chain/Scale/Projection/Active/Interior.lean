module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Harmonic
import UniqueCFT.Lattice.Report.Local

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical
open Equator.Window.Prediction (gap gap_le)
open Observation.Estimate.Single (origin)
open Recovery.Layer.Band (Tree)
open Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open UniqueCFT.Report (Law Reads)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

private theorem region_inside {m l : ℕ} {S : Finset (↥(box m))}
    (ht : ∀ j ∈ S, gap 0 j.val + 1 ≤ m) :
    Block.region 0 l (S.image Subtype.val) ⊆ box (Tree.combine m l - width l) := by
  intro x hx
  obtain ⟨z, hz, hxt⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  have hmargin := ht j hj
  have hbox : j.val ∈ box (m-1) := by
    rw [← origin (box (m-1)), ← gap_le]
    omega
  have hr := Block.tile_subset (c := 0) (L := l) hbox hxt
  have he : (m-1)*width l + l = Tree.combine m l - width l := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Tree.combine, Nat.succ_sub_one, Nat.succ_mul]
    omega
  rwa [Block.region_box, origin, he] at hr

private theorem array_depends {B : Type} [Fintype B] {m l : ℕ} (P : Sensor B 0 l)
    {S : Finset (↥(box m))} {f : Word B m → ℝ} (hf : Reads S f) :
    DependsOn (fun σ => (Law.array (Noise.laws P m 0 σ)).mean f)
      (Block.region 0 l (S.image Subtype.val) : Set Site) := by
  intro σ τ he
  apply Law.array_local hf
  intro j hj
  have hregion := Block.tile_subset (c := 0) (L := l) (Finset.mem_image_of_mem Subtype.val hj)
  have hread : P.read σ j.val = P.read τ j.val := by
    ext b
    exact P.support j.val b fun x hx => he x (hregion hx)
  simpa only [Noise.laws, Tree.child, smul_zero, zero_add] using hread

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) {m l : ℕ} (z t : ℝ)

theorem active_support (P : Sensor (A × Tag.Bits) 0 l) (a : A × Tag.Bits) :
    let K := Mask.update ψ f R e freq g m z t
    DependsOn (fun σ => ((Tree.one P m K).output.read σ 0).mass a)
      (Block.region 0 l ((active ψ f g m).image Subtype.val) : Set Site) := by
  intro K
  change DependsOn (fun σ => (Law.array (Noise.laws P m 0 σ)).mean (fun y => (K 0 y).mass a))
    (Block.region 0 l ((active ψ f g m).image Subtype.val) : Set Site)
  apply array_depends P
  intro x y hxy
  exact congrArg (fun Q : Law (A × Tag.Bits) => Q.mass a) (update_agree ψ f R e freq g z t 0 x y hxy)

theorem factor_support (P : Sensor (A × Tag.Bits) 0 l) (j : ↥(box m)) (b a : A × Tag.Bits) :
    let K := Mask.update ψ f R e freq g m z t
    DependsOn (factor K P j b a) (Block.region 0 l (((active ψ f g m).erase j).image Subtype.val) : Set Site) := by
  intro K
  unfold factor
  apply array_depends P
  intro x y hxy
  apply congrArg (fun Q : Law (A × Tag.Bits) => Q.mass a)
  apply update_agree ψ f R e freq g z t
  intro k hk
  by_cases hkj : k = j
  · subst k
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hkj, hxy k (Finset.mem_erase.mpr ⟨hkj,hk⟩)]

theorem output_interior (ht : ∀ j ∈ active ψ f g m, gap 0 j.val + 1 ≤ m)
    (P : Sensor (A × Tag.Bits) 0 l) (a : A × Tag.Bits) :
    let K := Mask.update ψ f R e freq g m z t
    DependsOn (fun σ => ((Tree.one P m K).output.read σ 0).mass a)
      (box (Tree.combine m l - width l) : Set Site) :=
  (active_support ψ f R e freq g z t P a).mono (Finset.coe_subset.mpr (region_inside ht))

theorem factor_interior (ht : ∀ j ∈ active ψ f g m, gap 0 j.val + 1 ≤ m)
    (P : Sensor (A × Tag.Bits) 0 l) (j : ↥(box m)) (b a : A × Tag.Bits) :
    let K := Mask.update ψ f R e freq g m z t
    DependsOn (factor K P j b a) (box (Tree.combine m l - width l) : Set Site) :=
  (factor_support ψ f R e freq g z t P j b a).mono
    (Finset.coe_subset.mpr (region_inside (fun k hk => ht k (Finset.mem_of_mem_erase hk))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
