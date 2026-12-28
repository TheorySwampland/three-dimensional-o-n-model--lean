module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
import Mathlib.Data.Finset.Option

/-! Insert the original source as one additional active prediction.
The other boxes may include microscopic spectators, whose centres can
be arbitrarily close to each other. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable prediction)
open Wall.Prediction (Probe Local Pin mixed)

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ} {z : I → Site}
  {r : I → ℕ} {S : Finset I} {C M : ℝ} {Y : I → ℝ} {X : Probe} {F : I → Probe}

theorem with_source (hc : Pin C) (hC : 0 < C) (hs : 0 < s) (hX : Local X s M)
    (hz : Thermal.Dose.Prediction.Clear z r S)
    (ho : ∀ i, 4 * (s : ℝ) + 4 * r i + 2 < ‖z i‖)
    (hf : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site))
    (hy : ∀ i, 0 ≤ Y i) (ha : ∀ i ∈ S, C * prediction (F i) (r i) ≤ Y i)
    (hi : ∀ i ∉ S, ∀ σ, |F i σ| ≤ Y i) : |mixed X z F| ≤ C * M * ∏ i, Y i := by
  let Z := fun j : Option I => j.elim 0 z
  let R := fun j : Option I => j.elim s r
  let G := fun j : Option I => j.elim X F
  let W := fun j : Option I => j.elim (C*M) Y
  let A := Finset.insertNone S
  have hn : none ∈ A := by simp [A]
  have ht (i : I) : some i ∈ A ↔ i ∈ S := by simp [A]
  have hclear : Thermal.Dose.Prediction.Clear Z R A := by
    intro i h
    rcases i with _ | i
    · refine ⟨hs,?_⟩
      rintro (_|j) hij
      · exact (hij rfl).elim
      · simpa [Z,R] using ho j
    · have hh := hz i ((ht i).mp h)
      refine ⟨hh.1,?_⟩
      rintro (_|j) hij
      · simpa [Z,R,add_comm (4 * (s : ℝ)) (4 * r i)] using ho i
      · exact hh.2 j (fun e => hij (congrArg some e))
  have hb (i : Option I) : IsBoundedObservable (G i) := by
    cases i with
    | none => exact hX.bounded
    | some i => exact hf i
  have hl (i : Option I) : DependsOn (G i) (box (max 1 (R i)) : Set Site) := by
    cases i with
    | none => simpa [G,R,max_eq_right (show 1 ≤ s from hs)] using hX.depends
    | some i => exact hd i
  have hw (i : Option I) : 0 ≤ W i := by
    cases i with
    | none => exact mul_nonneg hC.le hX.nonneg
    | some i => exact hy i
  have hu (i : Option I) (h : i ∈ A) : C * prediction (G i) (R i) ≤ W i := by
    cases i with
    | none => exact mul_le_mul_of_nonneg_left hX.predict hC.le
    | some i => exact ha i ((ht i).mp h)
  have hv (i : Option I) (h : i ∉ A) (σ : SpinConfiguration 2) : |G i σ| ≤ W i := by
    cases i with
    | none => exact (h hn).elim
    | some i => exact hi i ((ht i).not.mp h) σ
  have h := Thermal.Dose.Prediction.product (XY.freeState_free NonGaussian.Threshold.betaChi_pos.le)
    hC (fun j hj => hc _ (hclear j hj).1) hclear hb hl hw hu hv
  have he (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext i
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simpa only [Fintype.prod_option, Z, G, W, Option.elim_none, Option.elim_some,
    he, mixed, vacuum] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
