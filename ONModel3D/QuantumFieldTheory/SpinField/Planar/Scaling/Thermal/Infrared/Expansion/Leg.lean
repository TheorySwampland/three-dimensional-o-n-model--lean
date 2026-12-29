module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Source

/-! Pass positive word and replica tests to the highest component
of an inverse radial orbit. Each test may use its own regularization.
Only one insertion between two endpoints occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Stress.Insertion.Radial hiding Band
open Critical.Interaction hiding radius
open Stress.Geometry
open Dose.Leg
open Dose.Neutral (wedge)
open Dose.Neutral.Fourier (Label Cut)
open Dose.Neutral.Dipole (vacuum)
open Correlation (tick tick_unit)
open Channel (ground)
open Wedge (matrix legs)
variable {K : Kernel 2} {Δ e J p : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Magnetic K Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {u : ℕ → Magnetic K Δ} {φ : ℕ → ℕ}
    {h : Dose.Leg.Geometry K Δ}

structure Leg (h : Dose.Leg.Geometry K Δ) (e : ℝ)
    (f : F →ₗ[ℝ] Magnetic K Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) : Prop where
  unit : ∃ A, f A = vacuum K Δ ∧ ∀ j, Tendsto (fun i => R j i A) atTop (𝓝 0)
  word : ∀ n (b : Label n), Admissible f R (b.read K Δ)
  insert : ∀ n (b : Label (n+1)) (c : Cut b),
    Tangential f R (c.rest.read K Δ) (fun y =>
      ⟪y,c.mixed K Δ⟫_ℝ * c.pair.mean K Δ -
        ⟪y,c.pair.read K Δ⟫_ℝ * ⟪vacuum K Δ,c.mixed K Δ⟫_ℝ)
  cross : ∀ d : ℝ, ∃ i : Fin 3, ∀ᶠ k in atTop, ∀ b, ∃ a,
    Tangential f R (ground h e) a ∧
    ∀ y, Eigen (magneticExtension K) Δ d y →
      a y = wedge (matrix i (legs i d e y (ground h e)) k b) false true

theorem Leg.source (hl : Leg h e f R) (hφ : StrictMono φ)
    (hr : Represents f R φ u) (hu : Wedge.Inverse (magneticExtension K) Δ J p (u 0) tick u)
    (hn : ∀ j, u j ∈ Insert.neutral K Δ) :
    Wedge.Source h e p (u 0) J tick u := by
  refine ⟨hu,hn,?_,?_⟩
  · intro j
    obtain ⟨A,hA,ht⟩ := hl.unit
    rw [← hA]
    exact tendsto_nhds_unique (hr j A) ((ht j).comp hφ.tendsto_atTop)
  intro d y hy hd _
  have ha : ∀ z, Admissible f R z → 0 ≤ ⟪y,z⟫_ℝ := by
    intro z hz
    refine ge_of_tendsto' (hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))) fun j => ?_
    rw [real_inner_smul_left]
    exact mul_nonneg (Real.rpow_nonneg (tick_unit j).1.le d) (hz.positive hr hφ j)
  refine ⟨⟨fun n b => ha _ (hl.word n b),
    fun n b c => (hl.insert n b c).read ha⟩,?_⟩
  obtain ⟨i,hi⟩ := hl.cross d
  refine ⟨i,hi.mono fun k hk b => ?_⟩
  obtain ⟨a,hb,he⟩ := hk b
  rw [← he y hd]
  exact hb.read ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
