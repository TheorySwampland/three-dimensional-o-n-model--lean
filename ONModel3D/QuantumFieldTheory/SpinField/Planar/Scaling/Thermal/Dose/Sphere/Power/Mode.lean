module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

/-! Every nonzero radial state meets a finite band. Select
the lowest visible energy in that band using the diagonal
heat response at one positive time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress
open Stress.Insertion.Radial
open Stress.Multiple.Expansion
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d p q t : ℝ} {x : Space G Δ}

def First (b : Modes G Δ p) (x : Space G Δ) (i : Index G Δ p) : Prop :=
  ⟪(b.basis i).val,x⟫_ℝ ≠ 0 ∧
  ∀ j, ⟪(b.basis j).val,x⟫_ℝ ≠ 0 → b.degree i ≤ b.degree j

theorem visible (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ≠ 0) : ∃ p ≥ (0:ℝ), x ∉ (Band G Δ p)ᗮ := by
  by_contra! h
  have hu := time_radius zero_le_one
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hu.1.le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos zero_lt_one))
  have hz : ‖flow G Δ (Real.exp (-1)) x‖ ≤ 0 := by
    have hl := hlim.mul_const ‖x‖
    rw [zero_mul] at hl
    refine ge_of_tendsto' hl fun n => ?_
    rw [← Real.rpow_natCast]
    exact orthogonal_decay hc hb (Nat.cast_nonneg n) hu (h _ (Nat.cast_nonneg n))
  have he := Sphere.strict hc hb zero_le_one hx
  rw [norm_le_zero_iff.mp hz,inner_zero_right] at he
  exact he.false

theorem first (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : ∀ p, FiniteDimensional ℝ (Band G Δ p)) (hx : x ≠ 0) :
    ∃ p ≥ (0:ℝ), ∃ b : Modes G Δ p, ∃ i, First b x i := by
  classical
  obtain ⟨p,hp,hs⟩ := visible hc hb hx
  let b := modes hc hb (hf p)
  let I := Finset.univ.filter fun i => ⟪(b.basis i).val,x⟫_ℝ ≠ 0
  have hn : I.Nonempty := by
    by_contra hn
    have hz (i) : ⟪(b.basis i).val,x⟫_ℝ = 0 := by
      by_contra hi
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    have hu := (b.residual x).1
    simp only [Modes.component,hz,zero_smul,Finset.sum_const_zero,sub_zero] at hu
    exact hs hu
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image I b.degree hn
  exact ⟨p,hp,b,i,(Finset.mem_filter.mp hi).2,fun j hj =>
    hl _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power
end
