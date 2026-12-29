module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.RootChange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.RootAgreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Differential

/-! Coordinate substitution acts on the actual root posterior, after applying the translated layer sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB}
    {a b : ι → MvPowerSeries ι ℝ}

theorem root_substitution (e : Estimates hB) (hh : Homogeneous q)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (h : Series ι (regular hB)) (h0 : Series.term 0 h = 0)
    (g0 : Series.term 0 (change a h) = 0) (i : Site) (f : regular hB) :
    change b (lift ((weight_root e (change a h) g0 hh i).gamma i) (Series.embed f)) =
      lift ((weight_root e h h0 hh i).gamma i) (Series.embed f) := by
  rw [Density.change_gamma (w := weight_root e h h0 hh i) ha hb hab hba _ i,change_embed hb]
  let H := linear (Meet.Restart.Layer.touchMap hB hh i) h
  have hH : Series.term 0 H = 0 := by unfold H; rw [term_linear,h0,map_zero]
  have hG : Series.term 0 (change a H) = 0 := (change_initial ha H).trans hH
  have hv : vectorWeight e (change a H) hG = weight_root e (change a h) g0 hh i := by
    revert hG
    unfold H
    rw [change_linear]
    exact fun _ => rfl
  have hB' : Series.term 0 (change b (change a H)) = 0 :=
    (change_initial hb _).trans hG
  have ht := weight_motion e ha hb hab hba (change a H) hG hB'
  have hu : vectorWeight e (change b (change a H)) hB' = weight_root e h h0 hh i := by
    clear ht
    revert hB'
    rw [change_undo hb ha hba]
    exact fun _ => rfl
  rw [hu,hv] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
