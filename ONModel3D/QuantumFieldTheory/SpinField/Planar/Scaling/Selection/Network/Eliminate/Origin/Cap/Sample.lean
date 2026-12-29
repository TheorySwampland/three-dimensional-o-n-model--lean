module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Rough.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Each
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Front

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Construction (ExteriorWallBound)
open Stress.Fixed.Gap.Report (Outside)
open Stress.Multiple.Expansion.Window (Table)
open Thermal.Exclusion.Delete.Exterior
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {X : ℕ → Observable} {C D M U B R : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Shell.Slots} {v : ℝ}

private theorem transfer_le {x y a b : ℝ} (hxy : |x-y| ≤ a) (hy : |y| ≤ b) :
    |x| ≤ b+a := by
  have h := abs_sub_le x y 0
  rw [sub_zero,sub_zero] at h
  exact h.trans ((add_le_add hxy hy).trans_eq (add_comm ..))

/-- Each extra slot contributes one local measurement. All the
measurements lie between the distinguished insertion and the exterior
table. The empty list therefore tests the original insertion itself. -/
def Samples (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (r : ℕ → ℕ) (X : ℕ → Observable) (A : Table ι)
    (s : Shell.Slots) (M v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ i in atTop,
    ∃ w : Motion.Front (Packing.sites s).card (r i) (X i),
      w.inside (256 * r i) ∧ Motion.Prices (Packing.sites s) M
        (fun j : Fin (Packing.sites s).card => prediction (w.read j.succ) (w.radius j.succ)) ∧
      |v - ∫ σ, w.total σ * read S z (a i) A σ ∂ν.toMeasure| ≤ ε

private theorem empty_word {n : ℕ} {Y : Observable} (w : Motion.Front 0 n Y) :
    w.total = Y := by
  have hz (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext y
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  funext σ
  simp only [Motion.Front.total, Stress.Fixed.Construction.boxWord, Fin.prod_univ_succ,
    w.first, w.near, hz]
  simp

theorem Samples.terminal (h : Samples ν S z a r X A [] M v) {L : ℝ} (hv : |v| ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ i in atTop, |∫ σ, X i σ * read S z (a i) A σ ∂ν.toMeasure| ≤ L + ε := by
  refine (h ε hε).mono fun i ⟨w, _, _, hw⟩ => ?_
  have he : w.total = X i := empty_word w
  rw [he, abs_sub_comm] at hw
  exact transfer_le hw hv

/-- Passing to the shell limit costs a single packing factor for
each slot even when the exterior bound varies with the mesh. -/
theorem Samples.bound (h : Samples ν S z a r X A s M v) (hC : 0 < C)
    (hc : Motion.WallCost C) (hr : Tendsto r atTop atTop)
    (hU : 0 ≤ U) (hx : ∀ᶠ i in atTop, prediction (X i) (r i) ≤ U)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 B))
    (he : ∀ᶠ i in atTop, ∀ Y : Observable, IsBoundedObservable Y →
      DependsOn Y (box (256 * r i) : Set Site) →
      prediction Y (256 * r i) ≤ Packing.density (C * M) s * (C * U) →
      |∫ σ, Y σ * read S z (a i) A σ ∂ν.toMeasure| ≤ b i) :
    |v| ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i, ⟨w, hi, hw, ha⟩, hi', hxi, hei, hbi⟩ :=
    ((h _ (half_pos hε)).and_eventually ((hr.eventually_ge_atTop 1).and
      (hx.and (he.and (hb.eventually_le_const (lt_add_of_pos_right B (half_pos hε))))))).exists
  have hpr := price w hC hc (by omega) hi hU hxi hw
  have hh := transfer_le ha ((hei w.total w.bounded (w.support hi) hpr).trans hbi)
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
