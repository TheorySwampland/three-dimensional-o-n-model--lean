module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Hankel

/-! One limiting test at successive radii identifies the inverse
radial orbit exactly. Reading the shifted test at the same mesh avoids
an exchange of the two limiting operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Stress.Insertion.Radial hiding Band
open Correlation (tick tick_unit tick_add)
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ J p : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space G Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {u : ℕ → Space G Δ} {φ : ℕ → ℕ}

def Nested (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) : Prop :=
  ∀ j A, ∃ B, f B = flow G Δ (tick 1) (f A) ∧
    Tendsto (fun i => R j i A - R (j+1) i B) atTop (𝓝 0)

def Represents (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ)
    (φ : ℕ → ℕ) (u : ℕ → Space G Δ) : Prop :=
  ∀ j A, Tendsto (fun i => R j (φ i) A) atTop (𝓝 ⟪u j,f A⟫_ℝ)

variable (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hs : Separates (Stress.Insertion.Radial.Band G Δ J) f)
    (hn : Nested f R)
include hc ho hs hn

theorem Represents.restore (hh : Represents f R φ u) (hφ : StrictMono φ)
    (hu : ∀ j, u j ∈ Stress.Insertion.Radial.Band G Δ J) (j : ℕ) :
    flow G Δ (tick j) (u j) = u 0 := by
  have he (k) : flow G Δ (tick 1) (u (k+1)) = u k := by
    apply sub_eq_zero.mp
    refine hs _ (Submodule.sub_mem _
      (band_invariant hc ho (tick_unit _) J _ (hu _)) (hu k)) ?_
    intro A
    obtain ⟨B,hB,hAB⟩ := hn k A
    have hm := tendsto_nhds_unique ((hh k A).sub (hh (k+1) B))
      (hAB.comp hφ.tendsto_atTop)
    rw [sub_eq_zero,hB,← flow_symm hc ho (tick_unit _)] at hm
    rw [real_inner_comm,inner_sub_left,hm,sub_self]
  induction j with
  | zero => simp only [tick,pow_zero,inv_one,flow_one hc ho]
  | succ j ih => rw [tick_add,← flow_mul hc ho (tick_unit _) (tick_unit _),he,ih]

theorem orbit (hb : FiniteDimensional ℝ (Stress.Insertion.Radial.Band G Δ J))
    (hR : ∀ A, ∃ C : ℝ, ∀ j, ∀ᶠ i in atTop, |R j i A| ≤ C * price p j)
    (hz : ∀ j A, f A ∈ (Stress.Insertion.Radial.Band G Δ J)ᗮ →
      Tendsto (fun i => R j i A) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → Space G Δ), StrictMono φ ∧
      Represents f R φ u ∧ Wedge.Inverse G Δ J p (u 0) tick u := by
  obtain ⟨φ,u,hφ,hu,⟨C,hC⟩,hm⟩ := represent hs hR hz
  refine ⟨φ,u,hφ,hm,tick_unit,?_,hb,hu,Represents.restore hc ho hs hn hm hφ hu,C,?_⟩
  · exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ)<2)).inv_tendsto_atTop
  intro j
  rw [norm_smul_of_nonneg (Real.rpow_nonneg (tick_unit j).1.le _),
    tick,Real.inv_rpow (by positivity)]
  change (price p j)⁻¹ * ‖u j‖ ≤ C
  rw [inv_mul_le_iff₀ (price_pos p j),mul_comm]
  exact hC j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
