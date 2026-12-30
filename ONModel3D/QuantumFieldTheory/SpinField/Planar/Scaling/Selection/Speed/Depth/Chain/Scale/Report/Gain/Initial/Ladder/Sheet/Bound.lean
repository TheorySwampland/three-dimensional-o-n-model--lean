module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Range
import Mathlib.Tactic.Linarith

/-! Finite reconstructions at the chosen resolution. A bounded
regrouping can always be used as the fixed experiment. At the first
step the second experiment is the projection on the entire tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Index)
open Recovery.Layer.Band.Tree (grouped combine)
open Draw (Rebuild projection)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)

variable {A B C : Type} [Fintype A] [MeasurableSpace A] [Fintype B] [MeasurableSpace B]
    [Fintype C] [MeasurableSpace C]
    {c : Site} {L q r G : ℕ} {m d ε δ : ℝ} {ν : Mesh.Grid.Law}

def Projects (ν : Mesh.Grid.Law) (q r : ℕ) (m δ : ℝ) (P : Sensor A c L) : Prop :=
  Nonempty (Rebuild P volume (projection ν c L q r m) δ)

variable {P : Sensor A c L} {Q : Sensor B c L} {T : Sensor C c L}

theorem Projects.mono (h : Projects ν q r m δ P) (hd : δ ≤ ε) : Projects ν q r m ε P :=
  h.map fun D => D.mono hd

variable (R : Range ν ε G q m)

structure Range.Fine (r : ℕ) : Prop where
  positive : 0 < r
  wide : ((q*r:ℕ):ℝ)⁻¹ ≤ R.wide
  narrow : ((q*r:ℕ):ℝ)⁻¹ ≤ R.narrow

theorem Range.δ_pos : 0 < R.δ := by linarith only [R.reserve,R.half]

theorem Range.high (hf : R.Fine r) (h : Projects ν q r m R.τ P) :
    HeightTable ν (Index q) q R.wide R.K m R.δ P := by
  obtain ⟨D⟩ := h
  exact (height_projection R.height hf.positive (one_le_two.trans R.large)
    hf.wide R.positive D).mono (R.half.trans (half_le_self R.δ_pos.le))

theorem Range.low (hf : R.Fine r) (h : Projects ν q r m R.τ P) :
    FixedTable ν q R.wide R.K m (R.δ/2) P := by
  obtain ⟨D⟩ := h
  exact ((height_projection R.height hf.positive le_rfl hf.wide R.positive D).fixed
    (by simpa only [mul_one] using R.large) R.positive).mono R.half

variable [MeasurableSingletonClass A]

theorem Range.low_group (hν : IsFreeBoundaryState betaChi ν) (hf : R.Fine r)
    (h : Projects ν q r m R.τ P) {g : ℕ} (hg : g ≤ G) :
    FixedTable ν q R.wide R.K m (R.δ/2) (grouped P g) := by
  obtain ⟨D⟩ := h
  have hs := height_projection R.height hf.positive le_rfl hf.wide R.positive D
  exact ((hs.group hν g R.broad.le (R.rate L _ hg)).fixed (by linarith) R.positive).mono
    (R.cost _ hg)

variable [MeasurableSingletonClass B] [MeasurableSingletonClass C]

theorem Range.optional (hf : R.Fine r) (hL : R.N ≤ L)
    (hp : Projects ν q r m R.τ P) (hq : Projects ν q r m R.τ Q)
    (S : Set Site) (a : Law A) : Everywhere ((masked P a S).pair Q) ε :=
  Valid.optional (R.single L hL) R.δ_pos.le ((R.low hf hp).mono (half_le_self R.δ_pos.le))
    (R.high hf hq) S a

theorem Range.first [Nonempty A] [Nonempty B] (hf : R.Fine r) (hL : R.N ≤ L)
    (hp : FixedTable ν q R.wide R.K m (R.δ/2) P)
    (hq : FixedTable ν q R.wide R.K m (R.δ/2) Q)
    (ht : Projects ν q r m R.τ T) (S : Set Site) : Everywhere ((mix P Q S).pair T) ε :=
  Valid.mix_first (R.single L hL) R.δ_pos.le hp hq (R.high hf ht) S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
