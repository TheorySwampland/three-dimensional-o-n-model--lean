module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Request

/-! Choose a common restart stage for every required budget, erased
set and cut in the fixed tree. Only budgets that arise from actual
requests are considered. -/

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

namespace Window

variable {R : Experiment.Layout m} {j n : ℕ}
    {v v' : Experiment.Rows R B} {h : Experiment.Extends L R n}
    {a : Finset ↥L.nodes}

open Filter

variable {ι : Type*} {l : Filter ι} {W : ι → Finset Site} {R₀ : ∀ i, Experiment.Rows (region L (W i)) B}
    {a₀ : ℕ} {c ε : ℝ}

def budgets (a : ℕ) (c ε : ℝ) : Finset ℝ :=
  insert (ε/32) ((range (a+1)).image (fun n : ℕ => c*exp n))

theorem budget {T : Type} {M : Layout T} {I : Finset T}
    (h : Cut.Request M a₀ c ε I δ) : δ ∈ budgets a₀ c ε := by
  cases h with
  | batch _ _ _ _ _ small =>
    exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le small),rfl⟩)
  | single => exact mem_insert_self _ _

def Complete (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (l : Filter ι) (L : Experiment.Layout m) (W : ι → Finset Site)
    (R₀ : ∀ i, Experiment.Rows (region L (W i)) B)
    (p : PricesAt B m Z) (j a : ℕ) (c ε χ : ℝ) (i : ι) :=
  ∀ D A δ, δ ∈ budgets a c ε → 0 < δ →
    Limit ν t l L W R₀ p j D A δ χ →
      estimate hν t (R₀ i) (restore (R₀ i) ∅ ρ.kernel) p j D A δ χ

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (l : Filter ι) (L : Experiment.Layout m) (W : ι → Finset Site)
    (R₀ : ∀ i, Experiment.Rows (region L (W i)) B) (p : PricesAt B m Z)
    (hl : L.Separate) (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (hχ : 0 ≤ χ) (hu : χ ≤ 1)
    (a : ℕ) (c ε : ℝ) :
    ∀ᶠ i in l, Complete hν t l L W R₀ p j a c ε χ i := by
  unfold Complete
  refine eventually_all.mpr fun D => eventually_all.mpr fun A => ?_
  have hm : ∀ᶠ i in l, ∀ δ : ↥(budgets a c ε), 0 < δ.val →
      Limit ν t l L W R₀ p j D A δ.val χ →
      estimate hν t (R₀ i) (restore (R₀ i) ∅ ρ.kernel) p j D A δ.val χ := by
    refine eventually_all.mpr fun δ => ?_
    by_cases hh : 0 < δ.val ∧ Limit ν t l L W R₀ p j D A δ.val χ
    · exact (hh.2.eventually hν hl hz hh.1 hχ hu).mono fun _ hi _ _ => hi
    exact .of_forall fun _ hd he => False.elim (hh ⟨hd,he⟩)
  exact hm.mono fun _ hi δ h => hi ⟨δ,h⟩

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
