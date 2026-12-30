module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Result

/-! An additional coarse report can be included at sufficiently
large scale ratios. A single grouping of the finer rows suffices
between this report and its parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross

open MeasureTheory StatisticalMechanics NonGaussian Critical Filter
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open UniqueCFT.Report (Law)

structure Outer (ε : ℝ) where
  positive : 0 < ε
  t : Tolerance ε
  V : Regroup (ε/2)
  s : Tolerance V.δ
  W : Regroup (V.δ/2)

variable {ν : Mesh.Grid.Law} {ε η B m : ℝ} {q r j L : ℕ} {c : Site}

def Outer.need (T : Outer ε) := min ε T.W.δ

theorem Outer.need_pos (T : Outer ε) : 0 < T.need := lt_min T.positive T.W.positive

theorem Outer.le (T : Outer ε) : T.need ≤ ε := min_le_left _ _

theorem outer (hε : 0 < ε) : Nonempty (Outer ε) := by
  obtain ⟨t⟩ := tolerance hε
  obtain ⟨V⟩ := regroup (half_pos hε)
  obtain ⟨s⟩ := tolerance V.positive
  obtain ⟨W⟩ := regroup (half_pos V.positive)
  exact ⟨⟨hε,t,V,s,W⟩⟩

structure Outer.Fits (T : Outer ε) (ν : Mesh.Grid.Law) (q r : ℕ) (m : ℝ) where
  depth : ℕ
  size : r = width (tri depth)
  threshold : T.V.start ≤ tri depth
  quiet : Weak ν q 1 m T.s.δ (tri depth)

theorem Outer.fits (T : Outer ε) (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (hB : 0 < B) (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r)
    (q : ℕ) (hm : 0 < m) :
    ∀ᶠ p : ℕ in atTop, Nonempty (T.Fits ν q (3^p) m) := by
  filter_upwards [tri_top.eventually_ge_atTop T.V.start,
    tri_top.eventually (Split.weak hν hη hB hg q 1 hm T.s.positive)] with p hp hw
  exact ⟨⟨p,(width_tri p).symm,hp,hw⟩⟩

variable {A H : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {P : Plan H (volume : Measure (Heights q))} {T : Outer ε}

set_option synthInstance.maxSize 512 in
theorem Outer.Fits.pair (F : T.Fits ν q r m) (hν : IsFreeBoundaryState betaChi ν)
    (hP : Split.Frozen P ν r m T.t.δ) (hj : F.depth + T.W.start ≤ j)
    {X : Sensor A c L} (hX : Everywhere X T.need)
    (S : Set Site) (a : Law (P.Alphabet (Row q r × Fin 2))) :
    Everywhere ((masked (Draw.grid P ν c (combine (tri j) L) r m) a S).pair
      (grouped X (tri j))) ε := by
  let g := tri (j-F.depth)
  have he : tri j = combine (tri F.depth) g := by
    unfold g
    rw [← tri_add,Nat.add_sub_of_le (by omega : F.depth ≤ j)]
  rw [he]
  exact large hν T.t T.V T.s T.W F.threshold (le_trans (by omega) (le_tri (j-F.depth)))
    (F.size.trans (Nat.mul_one _).symm) F.quiet hP X (hX.mono (min_le_right _ _)) S a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
