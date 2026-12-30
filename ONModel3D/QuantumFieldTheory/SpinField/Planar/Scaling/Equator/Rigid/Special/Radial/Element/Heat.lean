module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Unit
import Mathlib.Tactic.Linarith

/-! A positive part of each heat factor moves onto its magnetic word.
This allows times equal to zero at the magnetic ends. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Metric
open Axis.Purity.Insert (Grid)
open Axis.Probe (Letter Traces)
open Selection.Network.Mobius (Table)
open Equator.Loop.Time.Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j j_heat)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {m n : ℕ} {L : Fin m → Letter} {B : Fin n → Letter} {s : Fin m → ℝ} {d : Fin n → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "κ" => (fun a : ℝ => Equator.Loop.Time.Light.Plane.time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

private theorem split_table {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a/2) (hb : 16*δ < b/2) :
    κ (a/2) * g.op hW g.cell Z (a/2) (b/2) * κ (b/2) = g.op hW g.cell Z a b := by
  let P := g.point g.follows_cell hδ hZ
  have h₁ : 16*δ < a := by linarith
  have h₂ : 16*δ < b := by linarith
  rw [← g.point_op hW g.follows_cell hδ hZ ha hb, ← g.point_op hW g.follows_cell hδ hZ h₁ h₂,
    P.heat_op hν hW g.tends Current.bounded_twist hδ ha hb (show 0 < a/2 by linarith),
    add_halves, P.op_heat hν hW g.tends Current.bounded_twist hδ h₁ hb (show 0 < b/2 by linarith),
    add_halves]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M} {T : Traces hm}

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)

theorem table_entry (hs : ∀ i, 0 ≤ s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 ≤ d i) (hj : Function.Injective d) {u v : space g.Q}
    (hu : Radial.Magnetic.Reads T L s u) (hv : Radial.Magnetic.Reads T B d v)
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 32*δ < a) (hb : 32*δ < b) (z : ℂ) :
    ⟪J₀ u, R₀ (0,z) (g.op hW g.cell Z a b (R₀ (0,-z) (J₀ v)))⟫_ℂ =
      ((∫ y, wt g.Q L B y * Table.value (normalizedKernel g.Q)
        (Table.place (planePoint z) Z * Table.monic (l L B) (Y s d a b y)) : ℝ) : ℂ) := by
  have ha' : 0 < a/2 := by linarith
  have hb' : 0 < b/2 := by linarith
  have h₁ : 16*δ < a/2 := by linarith
  have h₂ : 16*δ < b/2 := by linarith
  have h := table_positive g hW r hn (s := fun i => a/2 + s i) (d := fun i => b/2 + d i)
    (fun i => add_pos_of_pos_of_nonneg ha' (hs i)) (fun _ _ he => hi (add_left_cancel he))
    (fun i => add_pos_of_pos_of_nonneg hb' (ht i)) (fun _ _ he => hj (add_left_cancel he))
    (Radial.Magnetic.Reads.shift hν g.raw g.vanishing g.limit hn g.probe g.cluster hu hs ha')
    (Radial.Magnetic.Reads.shift hν g.raw g.vanishing g.limit hn g.probe g.cluster hv ht hb')
    hδ hZ h₁ h₂ z
  have hJ {c : ℝ} (hc : 0 < c) :=
    j_heat r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale hc
  rw [← hJ ha' u, ← hJ hb' v, plane_symm hν hW g.tends _ ha',
    plane_commute hν hW g.tends _ ha'.le, ← plane_commute hν hW g.tends _ hb'.le (0,-z)] at h
  simp only [shift_Y, add_halves] at h
  rw [← split_table g hW hδ hZ h₁ h₂, mul_apply_eq_comp, mul_apply_eq_comp]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
