module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Packet

/-! Moving sources below the comparison plane remain on its near side
after rounding both the observation radii and the mirror height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Packet

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction.Response (mesh)

variable {m : ℕ} {n : ℕ → ℕ} {y : Config 2 m} {r M : Fin m → ℝ} {ρ : ℝ}

theorem below_levels (P : Packet n y r M) (hn : Tendsto n atTop atTop)
    (hρ : 0 < ρ) (hh : ∀ i, 2*(y i 0 + r i) < ρ) :
    ∀ᶠ j in atTop, ∀ i, 2 * (P.x j i 0 + (P.q j i : ℤ)) ≤ Sphere.level ρ (n j) := by
  refine eventually_all.mpr fun i => ?_
  have hx := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp P.place i) 0
  have hi := ((hx.add (P.rad i)).const_mul 2).eventually_lt
    ((Sphere.level_limit hρ).comp hn) (hh i)
  filter_upwards [hi] with j hj
  let b := mesh (n j)
  change 2 * (b.val * (P.x j i 0 : ℝ) + b.val * (P.q j i : ℝ)) <
    b.val * (Sphere.level ρ (n j) : ℝ) at hj
  rw [← mul_add, mul_left_comm] at hj
  exact_mod_cast ((mul_lt_mul_iff_right₀ b.property).mp hj).le

theorem below (P : Packet n y r M) (hn : Tendsto n atTop atTop)
    (hρ : 0 < ρ) (hh : ∀ i, 2*(y i 0 + r i) < ρ) :
    ∀ᶠ j in atTop, Sphere.Below (Sphere.level ρ (n j)) (P.value j) := by
  filter_upwards [P.bounded, P.support, P.below_levels hn hρ hh] with j hb hs hl
  refine ⟨Construction.Transfer.group_bounded hb _ _,
    ⋃ i, (P.x j i + ·) '' (box (P.q j i) : Set Site),
    Set.finite_iUnion (fun i => (box (P.q j i)).finite_toSet.image _), ?_, ?_⟩
  · intro v hv
    obtain ⟨i, u, hu, rfl⟩ := Set.mem_iUnion.mp hv
    have hu' : u 0 ≤ (P.q j i : ℤ) := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu 0)).2
    change 2 * (P.x j i 0 + u 0) ≤ Sphere.level ρ (n j)
    exact le_trans (by omega) (hl i)
  · intro σ τ he
    rw [value_apply, value_apply]
    exact Finset.prod_congr rfl fun i _ => hs i fun u hu =>
      he _ (Set.mem_iUnion.mpr ⟨i, u, hu, rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Packet
end
