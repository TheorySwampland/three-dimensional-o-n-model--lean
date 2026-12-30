module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Menu

/-! Every power of three is covered. The common report can be
turned off on any prescribed set once the width ratio is large
enough to test the two finer reports separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open Sheet (Projects)

variable {A B H : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {ν : Mesh.Grid.Law} {ε m : ℝ} {q r j L : ℕ} {c : Site}
    {P : Sensor A c L} {Q : Sensor B c (combine 1 L)}
    {Y : Plan H (volume : Measure (Heights q))} {D : Design ν ε q r m}

theorem Menu.first (h : Menu D Y) (hL : D.test.N ≤ L)
    (hp : Projects ν q r m D.test.τ P) (S : Set Site) (a : Law A) :
    Everywhere ((Draw.grid Y ν c L r m).pair (masked P a S)) ε :=
  (Same.swap _ _).everywhere
    ((D.test.optional D.fine hL hp (h.projects _ _) S a).mono (min_le_left _ _))

theorem Menu.far (h : Menu D Y) (hν : IsFreeBoundaryState betaChi ν) (hj : D.cut < j)
    (hp : Everywhere P D.W.δ) (U : Set Site) (a : Law (Y.Alphabet (Row q r × Fin 2))) :
    Everywhere ((masked (Draw.grid Y ν c (combine (tri j) L) r m) a U).pair
      (grouped P (tri j))) ε := by
  obtain ⟨k,g,n,he,hk,hg,hr,hw⟩ := D.far j hj
  rw [he]
  exact large hν D.t D.V D.s D.W hk hg hr hw h.frozen P hp U a

variable [Nonempty A] [Nonempty B]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 500000 in
theorem Menu.adjacent (h : Menu D Y) (hν : IsFreeBoundaryState betaChi ν)
    (hL : D.test.N ≤ combine 1 L)
    (hp : Projects ν q r m D.test.τ P) (hq : Projects ν q r m D.test.τ Q)
    (j : ℕ) (U S : Set Site) (a : Law (Y.Alphabet (Row q r × Fin 2)))
    (hu : D.V.start ≤ tri j ∨ U = Set.univ) :
    Everywhere ((masked (Draw.grid Y ν c (combine (tri j) (combine 1 L)) r m) a U).pair
      (mix (grouped (grouped P 1) (tri j)) (grouped Q (tri j)) S)) ε := by
  have hG : 1 ≤ combine D.V.start 1 := Nat.le_add_left _ _
  by_cases hj : D.cut < j
  · have hb := D.test.adjacent hν hG D.fine hL hp hq (children (tri j) S)
    have hv := h.far hν hj
      (hb.mono ((min_le_right _ _).trans (min_le_right _ _))) U a
    exact ((Same.refl _).pair (same_mix_group (grouped P 1) Q (tri j) S)).everywhere hv
  by_cases hg : D.V.start ≤ tri j
  · obtain ⟨n,hn,hr,hf⟩ := D.near j (le_of_not_gt hj)
    exact middle hν D.test D.t D.V ((min_le_right _ _).trans (min_le_left _ _)) hG
      D.fine hL hg hr hf.positive hf.narrow (h.child n hn) h.frozen hp hq U S a
  obtain rfl := hu.resolve_left hg
  have he : combine (tri j) 1 ≤ combine D.V.start 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_of_not_ge hg)) _
  have hb := small hν D.test D.fine (hL.trans (Nat.le_add_left _ _)) he hp hq
    (h.projects _ _) S
  exact ((same_active _ a).pair (Same.refl _)).everywhere (hb.mono (min_le_left _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
