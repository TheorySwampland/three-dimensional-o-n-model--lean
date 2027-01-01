module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Family
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Retain the precise dependency set of a relabeled family. Its
original spin mass factors pointwise, including on exceptional outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

namespace Entry

variable {Y} {K : Reference.Channel (Block.width m) A} {n b : ℕ}
    {V : Kernel (↥S → A) J} {q : Ring}

theorem sample_uses (a : support K q ⊆ S) :
    (sample K q a).Uses ↑(support K q) := by
  intro x y he
  have h : Meet.Reading.project a x = Meet.Reading.project a y :=
    funext fun i => he _ i.property
  exact congrArg (fun z => (Meet.Erase.rows K q.2 q.1 z).mass) h

theorem Single.uses (h : Single K n b S D q) : (sample K q h.within).Uses D :=
  (sample_uses _).mono h.localize

theorem Bundle.uses (h : Bundle K n b D Y) : Y.Uses D :=
  fun _ _ he => h.reads he

theorem Bundle.obs_join {c : ℕ} (h : Bundle K n b D Y) (g : Bundle K n c E V)
    (hd : Disjoint D E) (i : I) (l : J) (σ : Ω) :
    (Y.join V).obs P (i,l) σ = Y.obs P i σ * V.obs P l σ :=
  Kernel.obs_join P h.uses g.uses hd i l σ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → Ring}

theorem Family.uses (h : Family K n b S D f) : h.read.Uses D :=
  Kernel.independent_uses (fun i => (h.item i).uses) (fun _ => Set.Subset.refl _)

theorem Family.obs (h : Family K n b S D f) (y : ∀ i, Output A (f i)) (σ : Ω) :
    h.read.obs P y σ = ∏ i, (sample K (f i) (h.item i).within).obs P (y i) σ :=
  Kernel.obs_independent P (fun i => sample_uses (h.item i).within)
    (fun _ _ he => Finset.disjoint_coe.mpr (h.apart he)) y σ

theorem Family.value (h : Family K n b S D f) (g : ∀ i, Output A (f i) → ℝ) :
    h.read.value P (fun y => ∏ i, g i (y i)) =
    ∏ i, (sample K (f i) (h.item i).within).value P (g i) :=
  Kernel.value_independent P (fun i => sample_uses (h.item i).within)
    (fun _ _ he => Finset.disjoint_coe.mpr (h.apart he)) g

end Entry

namespace Entry

attribute [local instance] Bundle.finite
variable {Y} {K : Reference.Channel (Block.width m) A} {n b : ℕ}

theorem Bundle.obs (h : Bundle K n b D Y) (y : I) (σ : Ω) :
    Y.obs P y σ = ∏ i, (sample K (h.item i) (h.within i)).obs P (h.index y i) σ := by
  let T := fun i => sample K (h.item i) (h.within i)
  refine Eq.trans ?_ (Kernel.obs_independent (T := T) P
    (fun i => sample_uses (h.within i)) (fun _ _ he =>
      Finset.disjoint_coe.mpr (h.separate he)) (h.index y) σ)
  exact congrArg (fun f => observe (reader P) S f σ) (funext fun x => h.product x y)

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
