module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Installed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Single

/-! Pay for the finite calibration at its own positions, using only
the norm of the installed children. The lower prefix is unchanged
including the first parent that reads a priced word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

open Experiment (Capacity Installed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open Precision.Activity (size)
open Calibration (Adjustment)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n M : ℕ} {K : Channel (width m) B} {β : Group3 →* Equiv.Perm B}
    {hc : Meet.Mixing.Interior K} {F H κ α : ℝ} {R : Adjustment B E m n}
    {ι : Type} {l : Filter ι} {a : Capacity hc F δ H} {q : Law B}

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem change (e : Installed a R q β M l) (i : ι)
    (hα : 0 ≤ α) (h : ∀ j z x, size (e.finite i j z x) ≤ α)
    (j : ℕ) (z : Site) (w : Word B m) (y : B) :
    |(rule hc 0 w).mass y - (e.rules i j z w).mass y| ≤ F * α := by
  change |(rule hc 0 w).mass y - ((rule hc 0 w).mass y + R.change q (e.finite i j z) w y)| ≤ _
  rw [← sub_sub,sub_self,zero_sub,abs_neg]
  exact (R.bound q _ hα (h j z) w y).trans (mul_le_mul_of_nonneg_right e.bound hα)

theorem controlled (e : Installed a R q β M l) (i : ι)
    (hs : ρ.kernel = rule hc 0) (hα : 0 ≤ α) (h : ∀ j z x, size (e.finite i j z x) ≤ α)
    (hv : Installs ρ.kernel (e.rules i) r k)
    (hk : ∀ w y, κ ≤ (ρ.kernel w).mass y / 2)
    (hC : 0 ≤ C) (hu : C ≤ 1) (hh : F * α ≤ C * κ) :
    Small ρ r univ C := by
  apply small hC hk _ hu
  intro j z _ _ w y
  by_cases hj : j ≤ k
  · rw [hv.1 j hj z,sub_self,abs_zero]
    exact (mul_nonneg (R.fee_nonneg.trans e.bound) hα).trans hh
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
  rw [hv.2 n z,hs]
  exact (change e i hα h n z w y).trans hh

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
