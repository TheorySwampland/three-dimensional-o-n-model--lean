module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric.Span

/-! A bounded radial band yields a finite positive Legendre expansion.
Each retained index satisfies the spin threshold at the band endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial MeasureTheory Real Matrix
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align complex_direction)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ}
    {F : Point 2 → Space G Δ} {W : Submodule ℝ (Space G Δ)}

theorem Equivariant.expansion (h : Equivariant F)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hW : Spin.Sector W) (hw : IsClosed (W : Set (Space G Δ)))
    (hF : ∀ x, radius x = 1 → F x ∈ W)
    (hp : 1 ≤ p) (hu : F unitAxis ∈ Radial.Band G Δ p) :
    ∃ c : ℕ → ℝ, Polar.Expansion F F (Finset.range (⌊p-1⌋₊+1)) c ∧
      ∀ l ∈ Finset.range (⌊p-1⌋₊+1), 0 ≤ c l ∧ (l:ℝ)+1 ≤ p := by
  have hv (t : ℝ) : turn G Δ 0 1 t (F unitAxis) ∈ W := by
    rw [turn,h _ (plane_orthogonal axis_distinct _) unitAxis axis_unit]
    exact hF _ ((radius_mulVec (plane_orthogonal axis_distinct _) _).trans axis_unit)
  have hz := vanishes hc hb hW hw hv hu
  obtain ⟨c,hc'⟩ := finite_zonal (N := ⌊p-1⌋₊) (continuous_reading hc _) (periodic hc _)
    (even hc _) fun n hn => hz n (by linarith only [Nat.lt_of_floor_lt hn])
  have he : Polar.Expansion F F (Finset.range (⌊p-1⌋₊+1)) c := by
    intro x y hx hy
    obtain ⟨t,ht,he⟩ := h.direction hc hx hy
    simp only [he,hc',ht,Polar.leg_cos]
  refine ⟨c,he,fun l hl => ⟨he.nonneg hl,?_⟩⟩
  have hh : (l:ℝ) ≤ (⌊p-1⌋₊:ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  exact le_sub_iff_add_le.mp (hh.trans (Nat.floor_le (sub_nonneg.mpr hp)))

theorem Equivariant.sum (h : Equivariant F)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hW : Spin.Sector W) (hw : IsClosed (W : Set (Space G Δ)))
    (hF : ∀ x, radius x = 1 → F x ∈ W)
    (hp : 1 ≤ p) (hu : F unitAxis ∈ Radial.Band G Δ p) :
    ∃ (s : Finset ℕ) (c : ℕ → ℝ), (∀ l ∈ s, 0 ≤ c l ∧ (l:ℝ)+1 ≤ p) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ⟪F unitAxis,F (point z)⟫_ℝ = ∑ l ∈ s, c l * Crossing.zonal l z.arg := by
  obtain ⟨c,he,hs⟩ := h.expansion hc hb hW hw hF hp hu
  refine ⟨_,c,hs,fun z hz => ?_⟩
  have hcos := Complex.norm_mul_cos_arg z
  rw [hz,one_mul] at hcos
  have hd : unitAxis ⬝ᵥ point z = cos z.arg := by simp [unitAxis,axis,point,hcos]
  simp only [he _ _ axis_unit (point_unit hz),hd,Polar.leg_cos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric
end
