module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Outer.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Outer.Reading

/-! Approximate the same interior point word at every sufficiently
large radius by a genuine exterior magnetic observable. Its
normalization includes the inverse Kelvin factor at the target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window

open Critical Filter MeasureTheory Stress QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial (Good state inv_injective inv_radius inv_twice)
open Stress.Shear.Positive (outside)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Recovery.Layer.Match
open Model (ball)
open scoped Topology Classical RealInnerProductSpace

variable {n : ℕ} {x : Config 2 n} {ψ : RealTest} {μ : FieldLaw 2} {ε : ℝ}
variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

theorem outer (hp : Pack.Probe μ ψ) (l : Fin n → Fin 2) (hx : Good x)
    (hsmall : ∀ j, Critical.Interaction.radius (x j) < 1/4) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∃ i : Fin n → Site, Function.Injective i ∧
      distant (ball N) (Finset.univ.image i) ∧
      ∃ (h : MemLp (magnetic ψ l i) 2 (normalizedLaw Q).toMeasure)
        (hi : h.toLp _ ∈ Radial.exterior s 0 (ball N)) (C : ℝ),
        ‖C • Radial.outward s 0 (ball N) ⟨_,hi⟩ -
          state (magneticExtension (normalizedKernel Q)) Δ l x‖ < ε := by
  let y := inversion ∘ x
  have hy : Function.Injective y := inv_injective.comp hx.1
  have hf (j) : 2 < radius (y j) := by
    change 2 < radius (inversion (x j))
    rw [inv_radius (hx.2.1 j),lt_inv_comm₀ (by norm_num) (Geometry.radius_pos (hx.2.1 j))]
    exact lt_trans (hsmall j) (by norm_num)
  let c := ∏ j, radius (x j) ^ (2 * Δ)
  have hc : 0 < c := Finset.prod_pos fun j _ =>
    Real.rpow_pos_of_pos (Geometry.radius_pos (hx.2.1 j)) _
  have hv : outside (normalizedKernel Q) Δ l y =
      c • state (magneticExtension (normalizedKernel Q)) Δ l x := by
    have hi : inversion ∘ y = x := funext fun j => inv_twice _
    rw [outside,hi]
    simp only [y,Function.comp_apply,inv_twice,c]
  obtain ⟨δ,hd,hδ⟩ := Outer.approximate s.geometry.conformal l hy
    (fun j => lt_trans (by norm_num) (hf j)) (mul_pos hc he)
  filter_upwards [grid_injective hy,Outer.grid_distant hf,near hp Δ y hd] with N hi hb hn
  let i := grid N ∘ y
  obtain ⟨ha,hu⟩ := hδ (fun j => density Δ ψ N (i j)) hn
    (fun j => nonneg hp Δ N (i j)) (fun j => mass hp Δ N (i j))
  obtain ⟨h,hi',h'⟩ := Outer.reading s hp N i l ha
  refine ⟨i,hi,hb,h,hi',c⁻¹ * ((ball N).val^Δ / (∫ z, ψ z))^n,?_⟩
  rw [mul_smul,h']
  rw [hv] at hu
  have ht := (inv_mul_lt_iff₀ hc).mpr hu
  rwa [← Real.norm_of_nonneg (inv_nonneg.mpr hc.le),← norm_smul,smul_sub,
    inv_smul_smul₀ hc.ne'] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window
end
