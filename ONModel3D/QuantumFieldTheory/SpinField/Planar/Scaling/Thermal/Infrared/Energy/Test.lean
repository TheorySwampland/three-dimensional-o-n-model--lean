module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Limit

/-! Finite tests against nonnegative sums of radial partial waves.
Each narrow band is first evaluated at its upper endpoint energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial Filter MeasureTheory Matrix
open Trigonometric (Equivariant)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b t : ℝ}
    {W : Submodule ℝ (Space G Δ)} {F : Point 2 → Space G Δ}
    {x y : Space G Δ} {Q : Tensor}
variable {e δ ε : ℝ} {ι : Type*} {s : Finset ι} {d r : ι → ℝ} {z : ι → ℂ}

/-- A closed radial sector together with a directional family whose
energy starts at e. The floor need not be attained. -/
structure Family (W : Submodule ℝ (Space G Δ)) (F : Point 2 → Space G Δ) (e : ℝ) : Prop where
  closed : IsClosed (W : Set (Space G Δ))
  stable : ∀ t, UnitRadius t → ∀ x ∈ W, flow G Δ t x ∈ W
  sector : Spin.Sector W
  frame : Equivariant F
  mem : ∀ x, radius x = 1 → F x ∈ W
  floor : ∀ p < e, F unitAxis ∈ (Band G Δ p)ᗮ

structure Test (s : Finset ι) (d r : ι → ℝ) (z : ι → ℂ) (e : ℝ) : Prop where
  unit : ∀ i ∈ s, ‖z i‖ = 1
  positive : ∀ i ∈ s, 0 < r i
  small : ∀ i ∈ s, r i < 1
  check : ∀ b, e ≤ b → ∀ l : ℕ, (l:ℝ)+1 ≤ b →
    0 ≤ ∑ i ∈ s, d i * ((r i)^b * Crossing.zonal l (z i).arg)

theorem Test.radius (ht : Test s d r z e) {i : ι} (hi : i ∈ s) : UnitRadius (r i) :=
  ⟨ht.positive i hi,(ht.small i hi).le⟩

def sample (s : Finset ι) (d r : ι → ℝ) (z : ι → ℂ) (F : Point 2 → Space G Δ) :=
  ∑ i ∈ s, d i * ⟪F unitAxis,flow G Δ (r i) (F (point (z i)))⟫_ℝ

def frozen (s : Finset ι) (d r : ι → ℝ) (z : ι → ℂ) (b : ℝ) (F : Point 2 → Space G Δ) :=
  ∑ i ∈ s, d i * ((r i)^b * ⟪F unitAxis,F (point (z i))⟫_ℝ)

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

theorem cut_zero (hx : x ∈ (Band G Δ p)ᗮ) : cut hc hb p x = 0 := by
  have hh := cut_perp hc hb p x _ (cut_mem hc hb p x)
  rw [inner_sub_right,hx _ (cut_mem hc hb p x),zero_sub,neg_eq_zero] at hh
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp hh

theorem freeze (h : Family W F e) (ht : Test s d r z e) (hab : a ≤ b) :
    0 ≤ frozen s d r z b (piece hc hb a b F) := by
  let U := piece hc hb a b F
  have hm (x) (hx : radius x = 1) : U x ∈ W :=
    invariant hc hb _ _ h.closed h.stable (h.mem _ hx)
  have hu : U unitAxis ∈ Band G Δ b := upper hc hb hab _ _
  by_cases h₀ : U unitAxis = 0
  · change 0 ≤ frozen s d r z b U
    simp [frozen,h₀]
  have hp : 1 ≤ b := le_of_not_gt fun hl => h₀ (h.sector.low hl hu (hm _ axis_unit))
  have he : e ≤ b := by
    by_contra! hl
    apply h₀
    unfold U piece project
    rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply,cut_zero hc hb (h.floor _ hl),
      cut_zero hc hb (h.floor _ (hab.trans_lt hl)),sub_zero]
  obtain ⟨u,c,hc',hf⟩ := (equivariant hc hb a b h.frame).sum hc hb
    h.sector h.closed hm hp hu
  have hh : frozen s d r z b U =
      ∑ l ∈ u, c l * ∑ i ∈ s, d i * ((r i)^b * Crossing.zonal l (z i).arg) := by
    unfold frozen
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show ⟪U unitAxis,U (point (z i))⟫_ℝ = _ from hf (z i) (ht.unit _ hi),
      Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [show piece hc hb a b F = U from rfl,hh]
  exact Finset.sum_nonneg fun l hl =>
    mul_nonneg (hc' l hl).1 (ht.check b he l (hc' l hl).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
end
