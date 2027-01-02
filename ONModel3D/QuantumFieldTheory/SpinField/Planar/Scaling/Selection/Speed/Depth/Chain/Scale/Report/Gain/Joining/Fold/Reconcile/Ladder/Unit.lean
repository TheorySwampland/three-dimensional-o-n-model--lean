module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Pair

/-! Recover the positive-order vacuum coefficients from the actual centered row. A general finite formal law controls only the constant term of its total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder

open Network Actual Reference Finset PowerSeries WordJet
open Lag.Panel (Same localWords)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : Row (Test.tests A) X} {s j : ℕ} {S : Finset Site}

theorem expand_one (A : Type) [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset Site) : (Test.tests A).expand S (fun _ => 1) = (Test.tests A).one := by
  apply Test.injective
  ext z
  rw [Test.read_expand,Meet.Reading.Tests.expand,ContinuousMap.sum_apply,Test.read_one]
  simp only [Meet.Correction.Universal.tests,ContinuousMap.smul_apply,smul_eq_mul,
    Meet.Correction.Universal.value,one_mul,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem unit_read (a : Test.Dual A) (ha : a (Test.tests A).one = 1)
    (u : Row (Test.tests A) X) (S : Finset Site) (x : X) :
    Lag.read (localWords a u) s j x (S := S) 1 = 1 := by
  have hv : (1 : (↥S → A) → Direction) = fun _ => C (1:ℝ) := funext fun _ => (map_one _).symm
  rw [hv]
  ext k
  change coeff k (Lag.read (localWords a u) 0 j x (S := S) (fun _ => C (1:ℝ))) = _
  rw [Lag.Panel.real_read,expand_one]
  cases k with
  | zero => rw [Row.law_zero,ha]; simp
  | succ k => rw [Row.law_succ,u.unit]; simp

variable [FiniteDimensional ℝ X] {R : FormalMultilinearSeries ℝ X X}
    {U : ℤ → Expansion ℕ A X} {a : Test.Dual A}

theorem total (h : Same R U (localWords a u) s j)
    (hR : R 0 = 0) (ha : a (Test.tests A).one = 1)
    (hb : TreeJet.Baseline U s (-(j:ℤ))) (S : Finset Site) (x : X) :
    (TreeJet.table hb S x).law 1 = 1 := by
  have he := h.read_constant hR (fun _ : ↥S → A => 1) x
  simp only [map_one] at he
  have hh : (fun z => Lag.read (localWords a u) s j z (S := S) 1) = fun _ => 1 :=
    funext fun z => unit_read a ha u S z
  change Lag.read U s j x (S := S) (fun _ => 1) = _
  rw [← he]
  change Lag.replace R (fun z => Lag.read (localWords a u) s j z (S := S) 1) x = _
  rw [hh]
  simpa only [map_one] using Lag.replace_constant hR (1:ℝ) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder
end
