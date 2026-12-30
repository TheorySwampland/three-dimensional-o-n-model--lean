module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Power
import Mathlib.Tactic.Positivity

/-! Select the geometry and tolerances for every relative width in
a chain. The threshold at which the coarse table is weak precedes the
choice of the row subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross

open MeasureTheory StatisticalMechanics NonGaussian Critical Filter
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width)
open Equator.Window
open Recovery.Layer.Band.Tree (combine)

structure Design (ν : Mesh.Grid.Law) (ε : ℝ) (q r : ℕ) (m : ℝ) where
  t : Tolerance ε
  V : Regroup (ε/2)
  s : Tolerance V.δ
  W : Regroup (V.δ/2)
  test : Sheet.Range ν (min ε (min V.δ W.δ)) (combine V.start 1) q m
  fine : test.Fine r
  cut : ℕ
  near : ∀ j ≤ cut, ∃ n ≤ r, r = width (tri j) * n ∧ test.Fine n
  far : ∀ j > cut, ∃ k g n : ℕ, tri j = combine k g ∧ V.start ≤ k ∧ W.start ≤ g ∧
    r = width k * n ∧ Weak ν q n m s.δ k

variable {ν : Mesh.Grid.Law} {ε η B : ℝ}

theorem designs (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hB : 0 < B) (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r)
    (hA : Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀, ∀ᶠ m : ℝ in atTop, ∀ᶠ p : ℕ in atTop,
      Nonempty (Design ν ε q (3^p) m) := by
  obtain ⟨t⟩ := tolerance hε
  obtain ⟨V⟩ := regroup (half_pos hε)
  obtain ⟨s⟩ := tolerance V.positive
  obtain ⟨W⟩ := regroup (half_pos V.positive)
  obtain ⟨q₀,hq₀,h⟩ := Sheet.ranges hν ht hη hB hg hA
    (lt_min hε (lt_min V.positive W.positive)) (combine V.start 1)
  refine ⟨q₀,hq₀,fun q hq => ?_⟩
  filter_upwards [h q hq] with m hh
  obtain ⟨R⟩ := hh
  obtain ⟨b,hb⟩ := R.eventual.exists
  let a := W.start
  let n := 3^(a+b)
  obtain ⟨k₀,hk₀⟩ := (Split.weak hν hη hB hg q n R.positive s.positive).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (V.start + k₀ + a + b)] with p hp
  have ht (j : ℕ) (hj : b ≤ j) : R.Fine (3^j) :=
    hb.mono (Nat.pow_le_pow_right (by decide) hj)
  refine ⟨⟨t,V,s,W,R,ht p (by omega),p-b,?_,?_⟩⟩
  · intro j hj
    refine ⟨3^(p-j),Nat.pow_le_pow_right (by decide) (Nat.sub_le p j),?_,ht _ (by omega)⟩
    rw [width_tri,← pow_add,Nat.add_sub_of_le (show j ≤ p by omega)]
  · intro j hj
    let u := p-(a+b)
    have hv : V.start ≤ tri u := le_trans (by unfold u; omega) (le_tri u)
    have hw : W.start ≤ tri (j-u) := le_trans (by change a ≤ _; unfold u; omega) (le_tri _)
    have hu : u ≤ j := by unfold u; omega
    refine ⟨tri u,tri (j-u),n,?_,hv,hw,?_,hk₀ _ (le_trans (by unfold u; omega) (le_tri u))⟩
    · rw [← tri_add,Nat.add_sub_of_le hu]
    · unfold n u
      rw [width_tri,← pow_add,Nat.sub_add_cancel (show a+b ≤ p by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
