module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
import Mathlib.Tactic.Linarith

/-! The channels of a net and the smeared fields with tests near the origin
depend only on the spins of a cube. The two unused magnetic coordinates of
the channel vector are set to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Key Data color spin tests channel)
open scoped Topology

/-- The magnetic tests of an unused pair of coordinates. -/
def blank : Response.Test where
  left := 0
  right := 0
  stream := 0
  speed := 0
  compact_left := HasCompactSupport.zero
  compact_right := HasCompactSupport.zero
  compact_stream := HasCompactSupport.zero
  apart := by
    have h : tsupport ⇑(0 : RealTest) = ∅ := tsupport_eq_empty_iff.mpr rfl
    rw [h]
    exact Set.disjoint_empty _
  inner x hx := by
    have h : tsupport ⇑(0 : RealTest) = ∅ := tsupport_eq_empty_iff.mpr rfl
    rw [h] at hx
    exact hx.elim
  outer x hx := by
    have h : tsupport ⇑(0 : RealTest) = ∅ := tsupport_eq_empty_iff.mpr rfl
    rw [h] at hx
    exact hx.elim

theorem signal_blank (z : Spacing → Spacing) (e : Spacing) (σ : SpinConfiguration 2) :
    Response.Cell.signal z e (0 : RealTest) σ = 0 := by
  have h (x : Point 2) : Response.Cell.average (0 : RealTest) e.val x = 0 := by
    unfold Response.Cell.average
    exact integral_zero _ _
  simp only [Response.Cell.signal,h,zero_mul,mul_zero,tsum_zero]

theorem spin_local {I : Type} {T : Grid.Table I} {r : ℕ}
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site))
    (hv : ∀ i b j, DependsOn (T.velocity i b j) (box r : Set Site)) (z : Spacing → Spacing)
    (e : Spacing) : DependsOn (spin T z e blank 0) (box r : Set Site) := by
  intro σ τ h
  rw [spin_zero,spin_zero]
  funext y
  rcases y with ⟨i,_ | b,j⟩ | j
  · exact hs (i,j) h
  · exact hv i b j h
  · fin_cases j
    · exact (signal_blank z e σ).trans (signal_blank z e τ).symm
    · exact (signal_blank z e σ).trans (signal_blank z e τ).symm

theorem field_local {S : LatticeFamily} (hS : IsRawField S) (a z : Spacing) {f : RealTest}
    {ρ : ℝ} (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ ρ) {L : ℕ} (hL : ρ < a.val * (L+1)) (i : Fin 2) :
    DependsOn (fun σ => (z.val • S a σ) (componentTest i f)) (box L : Set Site) := by
  intro σ τ h
  have h₁ := (hS a).2 σ (componentTest i f)
  have h₂ := (hS a).2 τ (componentTest i f)
  refine congrArg (z.val * ·) (h₁.unique (h₂.congr_fun fun x => ?_))
  by_cases hx : x ∈ box L
  · rw [h x hx]
  have hz : f (fun i => a.val * (x i : ℝ)) = 0 := by
    by_contra hne
    have hn := hf _ (subset_tsupport _ hne)
    refine hx (mem_box_norm.mpr ?_)
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro j
    have hj := (norm_le_pi_norm (fun i => a.val * (x i : ℝ) : Point 2) j).trans hn
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos a.property] at hj
    have hlt : |(x j : ℝ)| < (L:ℝ)+1 := lt_of_mul_lt_mul_left (hj.trans_lt hL) a.property.le
    have hi : |x j| < (L:ℤ)+1 := by exact_mod_cast hlt
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.lt_add_one_iff.mp hi
  have h₃ (v : SpinSpace 2) :
      inner ℝ (componentTest (N := 2) i f (fun i => a.val * (x i : ℝ))) v = 0 :=
    (inner_componentTest (N := 2) i f _ v).trans (by rw [hz,zero_mul])
  exact congrArg (_ * ·) ((h₃ _).trans (h₃ _).symm)

/-- The conditional mean does not increase the first moment. -/
theorem project_first (b : Length.Band) (D : Finset Site) {W : SpinConfiguration 2 → ℝ}
    (hW : Continuous W) : (∫ σ, |Contact.project b D W σ| ∂(XY.freeState b).toMeasure) ≤
      ∫ σ, |W σ| ∂(XY.freeState b).toMeasure := by
  have hi : Integrable (fun σ => |W σ|) (XY.freeState b).toMeasure :=
    hW.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_update_of_gibbs (XY.freeState_gibbs b) D hi]
  exact integral_mono ((Contact.project_continuous b D hW).abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_update_of_gibbs (XY.freeState_gibbs b) D hi)
    fun σ => abs_integral_le_integral_abs

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M : ℝ} (t : Spacing) (ω : Grid.Net.Public H)

theorem tests_support (hM : 1 ≤ M) (c : ℝ) (y : Key (Grid.Net.Index k M)) (x : Point 2)
    (hx : x ∈ tsupport ⇑(tests W H k hk M 3 t ω blank c 0 y)) : ‖x‖ ≤ 101 * t.val * M := by
  have ht : 0 < t.val := t.property
  rcases y with ⟨i,b,j⟩ | j
  · have h := Sensor.sample_support (Limit.window W c) k hk ω.2.1 (H.height ω.2.2 i) b 3 t
      (Sensor.position k t 0 ω.2.1 i) hx
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    have hp : ‖Sensor.position k t 0 ω.2.1 i‖ ≤ t.val * (100*M) := by
      rw [Sensor.position,zero_add,norm_smul,Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left ((Scaling.Collision.norm_le_radius _).trans
        ((Grid.Net.radial hk hM i.val ω.2.1).mp i.property)) ht.le
    have h₂ := norm_le_norm_sub_add x (Sensor.position k t 0 ω.2.1 i)
    have h₃ : t.val ≤ t.val * M := le_mul_of_one_le_right ht.le hM
    linarith
  · have h₀ : tsupport ⇑(0 : RealTest) = ∅ := tsupport_eq_empty_iff.mpr rfl
    fin_cases j
    · change x ∈ tsupport ⇑(0 : RealTest) at hx
      rw [h₀] at hx
      exact hx.elim
    · change x ∈ tsupport ⇑(0 : RealTest) at hx
      rw [h₀] at hx
      exact hx.elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
