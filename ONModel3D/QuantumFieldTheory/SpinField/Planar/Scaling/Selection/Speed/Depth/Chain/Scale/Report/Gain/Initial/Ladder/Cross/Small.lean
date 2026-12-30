module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Transfer

/-! For a bounded width ratio the two candidate tables can be
grouped on the original tiles. The original table supplies the
moving heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction
open Recovery.Layer.Band.Tree (grouped combine combine_assoc)
open Recovery.Letter (Sensor)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open Sheet (Projects FixedTable)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {c : Site} {L M g G q r : ℕ}
    {ν : Mesh.Grid.Law} {m d K δ ε : ℝ}

theorem Everywhere.mono [MeasurableSpace A] {P : Sensor A c L}
    (h : Everywhere P δ) (he : δ ≤ ε) : Everywhere P ε :=
  fun n hn v hv => (h n hn v hv).trans he

theorem same_active (P : Sensor A c L) (a : Law A) :
    Same P (masked P a Set.univ) := by
  intro i
  simp only [masked_in _ _ (Set.mem_univ i)]
  exact Matching.refl _

theorem fixed_cast [MeasurableSpace A] {P : Sensor A c L} (h : FixedTable ν q d K m δ P)
    (e : L = M) : FixedTable ν q d K m δ (castWidth P e) := by
  subst M
  exact h

namespace Cross

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {P : Sensor A c L} {Q : Sensor B c (combine 1 L)}
    {Y : Sensor C c (combine g (combine 1 L))}

theorem small (hν : IsFreeBoundaryState betaChi ν) (R : Sheet.Range ν ε G q m)
    (hf : R.Fine r) (hL : R.N ≤ combine g (combine 1 L)) (hg : combine g 1 ≤ G)
    (hp : Projects ν q r m R.τ P) (hq : Projects ν q r m R.τ Q)
    (hy : Projects ν q r m R.τ Y) (S : Set Site) :
    Everywhere (Y.pair (mix (grouped (grouped P 1) g) (grouped Q g) S)) ε := by
  have hg' : g ≤ G := by
    refine le_trans ?_ hg
    exact (Nat.le_mul_of_pos_right _ (Mesh.Root.Block.width_pos 1)).trans (Nat.le_add_right _ _)
  have hp' := fixed_cast (R.low_group hν hf hp hg) (combine_assoc g 1 L)
  have hq' := R.low_group hν hf hq hg'
  have hs := R.first hf hL hp' hq' hy S
  have h := (same_group_group P g 1 (combine_assoc g 1 L) rfl).choice
    (Same.refl (grouped Q g)) S
  exact (Same.swap _ _).everywhere ((h.pair (Same.refl Y)).everywhere hs)

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
