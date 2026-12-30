module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Transport

/-! Linearity extends the dilation formula and the magnetic range
statement from monomials to arbitrary clean tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Planar.Recovery.Plane (futureSpace project space)
open Radial.Element (Admissible)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Critical.Interaction (Scales)
open Equator.Quiet.Level (Keeps)
open Equator.Quiet.Level.Disk (scale_keeps scaleField scaleTest scaleField_apply)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex


variable {Z : Table} {ρ a : ℝ}

private theorem monic_induction {P : Table → Prop} (hZ : Z ∈ Clean (ball 0 ρ))
    (h : ∀ {m : ℕ} (l : Fin m → Fin 2) {z : Fin m → Location}, Function.Injective z →
      (∀ i, z i ∈ ball 0 ρ) → P (monic l z))
    (h₀ : P 0)
    (hadd : ∀ S T, S ∈ Clean (ball 0 ρ) → T ∈ Clean (ball 0 ρ) → P S → P T → P (S+T))
    (hₛ : ∀ (c : ℝ) T, T ∈ Clean (ball 0 ρ) → P T → P (c • T)) : P Z := by
  classical
  refine Submodule.span_induction (p := fun T _ => P T) ?_ h₀ hadd hₛ hZ
  rintro _ ⟨u, hu, hi, rfl⟩
  let e := u.equivFin.symm
  have hw : Table.word u = monic (fun k => (e k).val.1) (fun k => (e k).val.2) := by
    rw [Table.word, ← Finset.prod_attach]
    exact (Equiv.prod_comp e (fun v : u => (MvPolynomial.X v.val : Table))).symm
  rw [hw]
  exact h _ (fun i j hij => e.injective (Subtype.ext (hi (e i).property (e j).property hij)))
    (fun i => hu _ (e i).property)

theorem stretch_ball {s : ℝ} (hs : 0 < s) (Δ : ℝ) (hZ : Z ∈ Clean (ball 0 ρ)) :
    stretch Δ s Z ∈ Clean (ball 0 (s*ρ)) := by
  refine clean_mono ?_ (clean_push (fun _ => s ^ Δ) (smul_right_injective Location hs.ne').injOn hZ)
  rintro _ ⟨x, hx, rfl⟩
  exact scaled_point hs hx

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends

variable (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {s Δ : ℝ} (hd : Scales g.Q Δ) (hs : 0 < s)

private theorem op_zero (hρ : 0 < ρ) (ha : 16 * ρ < a) : g.op hW g.cell 0 a a Ω = 0 := by
  have h := g.op_sub hW g.follows_cell hρ.le clean_one clean_one ha ha
  simpa only [sub_self, _root_.zero_apply] using DFunLike.congr_fun h Ω

include hn

set_option maxHeartbeats 900000 in
theorem transport_table {J : space g.Q →ₗᵢ[ℂ] H} (hj : Radial.Element.SmoothVacuum g hW J)
    {V : Motion H} (hV : ∀ x, V (J x) = J ((scale_keeps hd hs).act x))
    (hZ : Z ∈ Clean (ball 0 ρ)) (hρ : 0 < ρ) (ha : 16 * ρ < a) :
    g.op hW g.cell Z a a Ω ∈ Set.range J ∧
    V (g.op hW g.cell Z a a Ω) =
      g.op hW g.cell (stretch Δ s Z) (s*a) (s*a) Ω := by
  have hsa := scaled_clearance hs ha
  have hsr := mul_pos hs hρ
  refine monic_induction (P := fun Y => g.op hW g.cell Y a a Ω ∈ Set.range J ∧
    V (g.op hW g.cell Y a a Ω) = g.op hW g.cell (stretch Δ s Y) (s*a) (s*a) Ω)
    hZ (fun {_} l {_} hi hv => transport_monic g hW hn hd hs hj hV l hi hv hρ ha) ?_ ?_ ?_
  · rw [map_zero, op_zero g hW hρ ha, op_zero g hW hsr hsa, map_zero]
    exact ⟨⟨0, map_zero J⟩, rfl⟩
  · rintro S T hS hT ⟨⟨x, hx⟩, h₁⟩ ⟨⟨y, hy⟩, h₂⟩
    rw [map_add, g.op_add hW g.follows_cell hρ.le hS hT ha ha,
      g.op_add hW g.follows_cell hsr.le (stretch_ball hs Δ hS) (stretch_ball hs Δ hT) hsa hsa,
      _root_.add_apply, _root_.add_apply, map_add, h₁, h₂]
    exact ⟨⟨x + y, by rw [map_add, hx, hy]⟩, rfl⟩
  · rintro c T hT ⟨⟨x, hx⟩, h₁⟩
    rw [map_smul, g.op_smul hW g.follows_cell hρ.le hT ha ha,
      g.op_smul hW g.follows_cell hsr.le (stretch_ball hs Δ hT) hsa hsa,
      _root_.smul_apply, _root_.smul_apply, map_smul, h₁]
    exact ⟨⟨(c : ℂ) • x, by rw [map_smul, hx]⟩, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
