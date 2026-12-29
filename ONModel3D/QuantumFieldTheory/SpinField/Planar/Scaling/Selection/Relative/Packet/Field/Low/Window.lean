module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Approximate

/-! Realize every small separated inner word by the actual
translated magnetic probes, in the same physical ball and at
distinct sites of the prescribed letter box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window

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

open Stress.Shear.Net.Window (Atom interior_of_valid placed_total radial_eq)
open Stress.Insertion.Radial (Good state)

theorem exact_reading (hp : Pack.Probe μ ψ) (N : ℕ) (i : Fin n → Site) (l : Fin n → Fin 2)
    (hv : Valid (fun j => density Δ ψ N (i j))) :
    ∃ (h : MemLp (magnetic ψ l i) 2 (normalizedLaw Q).toMeasure)
      (hi : h.toLp _ ∈ Radial.interior Q 0 (ball N)),
      ((ball N).val^Δ / (∫ x, ψ x))^n • Radial.inward s 0 (ball N) ⟨_,hi⟩ =
        window (magneticExtension (normalizedKernel Q)) Δ l (fun j => density Δ ψ N (i j)) := by
  let c := (ball N).val^Δ / (∫ x, ψ x)
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos (ball N).property _) (integral_pos hp)
  let a : Block := ⟨n,l,fun j => density Δ ψ N (i j)⟩
  let z : Atom := ⟨a,interior_of_valid hv⟩
  have h := mem s ψ i l
  have he : c^n • h.toLp _ = Stress.Shear.Net.Window.placed s.regular.products Δ 0 (ball N) z :=
    scaled_word s ψ N i l h
  have hm : c^n • h.toLp _ ∈ Radial.interior Q 0 (ball N) := by
    rw [he,Radial.interior,placed_total s.regular s.moments Δ]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self z))
  have hi : h.toLp _ ∈ Radial.interior Q 0 (ball N) := by
    have hu := (Radial.interior Q 0 (ball N)).smul_mem (c^n)⁻¹ hm
    rwa [inv_smul_smul₀ (pow_pos hc n).ne'] at hu
  refine ⟨h,hi,?_⟩
  have hx := Radial.inward_single s 0 (ball N) (c^n • ⟨_,hi⟩) z he
  rw [map_smul,radial_eq s.geometry.conformal (show z.val.valid from hv)] at hx
  exact hx

theorem inner (hp : Pack.Probe μ ψ) (l : Fin n → Fin 2) (hx : Good x)
    (hsmall : ∀ j, radius (x j) < 1/4) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∃ i : Fin n → Site, Function.Injective i ∧ (∀ j, i j ∈ box N) ∧
      ∃ (h : MemLp (magnetic ψ l i) 2 (normalizedLaw Q).toMeasure)
        (hi : h.toLp _ ∈ Radial.interior Q 0 (ball N)),
        ‖((ball N).val^Δ / (∫ y, ψ y))^n • Radial.inward s 0 (ball N) ⟨_,hi⟩ -
          state (magneticExtension (normalizedKernel Q)) Δ l x‖ < ε := by
  obtain ⟨δ,hd,hδ⟩ := approximate s.geometry.conformal l hx he
  filter_upwards [grid_injective hx.1,grid_box hsmall,near hp Δ x hd] with N hi hb hn
  let i := grid N ∘ x
  obtain ⟨hv,hu⟩ := hδ (fun j => density Δ ψ N (i j)) hn
    (fun j => nonneg hp Δ N (i j)) (fun j => mass hp Δ N (i j))
  obtain ⟨h,hi',h'⟩ := exact_reading s hp N i l hv
  exact ⟨i,hi,hb,h,hi',by rw [h']; exact hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window
end
