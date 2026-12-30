module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Bound
import Mathlib.Tactic.Linarith

/-! A mixed pair of adjacent scales can be tested in the presence
of any admissible fixed table. The latter may be present only in part
of the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics NonGaussian Critical
open Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (grouped combine)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)

variable {A B C : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] [Nonempty C]
    {ν : Mesh.Grid.Law} {m d K δ ε : ℝ} {q G L r : ℕ} {c : Site}

omit [MeasurableSingletonClass A] in
theorem FixedTable.mask {P : Sensor A c L}
    (h : FixedTable ν q d K m δ P) (S : Set Site) (hδ : 0 ≤ δ) :
    ∃ a : Law A, FixedTable ν q d K m δ (masked P a S) := by
  obtain ⟨E,I,hE,hI,π,hπ,X,⟨D⟩⟩ := h
  refine ⟨D.blank,E,I,hE,hI,π,hπ,X.mask S,?_⟩
  rw [First.mask_rows]
  exact ⟨D.mask S hδ⟩

variable (R : Range ν ε G q m) {P : Sensor A c (combine 1 L)} {Q : Sensor B c L}
    {T : Sensor C c (combine 1 L)}

theorem Range.second (hν : IsFreeBoundaryState betaChi ν) (hG : 1 ≤ G)
    (hf : R.Fine r) (hL : R.N ≤ combine 1 L)
    (hp : FixedTable ν q R.narrow R.K m R.δ P)
    (hq : Projects ν q r m R.τ Q) (ht : Projects ν q r m R.τ T)
    (S : Set Site) : Everywhere (P.pair (mix (grouped Q 1) T S)) ε := by
  obtain ⟨D⟩ := hq
  obtain ⟨E⟩ := ht
  have hx := height_projection R.height hf.positive le_rfl hf.narrow R.positive D
  have hu := (R.rate L _ hG).2
  have hv := hx.group hν 1 R.thin.le (K := R.K)
    ⟨(R.rate L _ hG).1,hu.trans (half_le_self (zero_le_two.trans R.large))⟩
  have hb := height_projection R.height hf.positive (one_le_two.trans R.large) hf.narrow R.positive E
  exact Valid.mix_second (R.double _ hL) R.δ_pos.le hp (hv.mono (R.cost _ hG)) (hb.mono R.half) S

theorem Range.adjacent (hν : IsFreeBoundaryState betaChi ν) (hG : 1 ≤ G)
    (hf : R.Fine r) (hL : R.N ≤ combine 1 L)
    (hq : Projects ν q r m R.τ Q) (ht : Projects ν q r m R.τ T)
    (S : Set Site) : Everywhere (mix (grouped Q 1) T S) ε := by
  have hb : FixedTable ν q R.narrow R.K m R.δ T := by
    obtain ⟨E⟩ := ht
    exact ((height_projection R.height hf.positive le_rfl hf.narrow R.positive E).fixed
      (by simpa only [mul_one] using R.large) R.positive).mono
        (R.half.trans (half_le_self R.δ_pos.le))
  obtain ⟨a,ha⟩ := hb.mask ∅ R.δ_pos.le
  let M := mix (grouped Q 1) T S
  have he : Same M ((masked T a ∅).pair M) := by
    intro i
    simp only [Sensor.pair,masked_out T a (Set.notMem_empty i)]
    exact Matching.noise_left _ a
  exact he.symm.everywhere (R.second hν hG hf hL ha hq ht S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
