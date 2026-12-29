module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Covers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.TableTail

/-! The exterior-to-angular estimate for the two translated positive
insertions. Its spectral input concerns only events of fixed finite
magnetic rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology
open Recovery.Block
open Recovery.Cell (information read Row)
open Recovery.Block.Unit (Moving)


open Stress.Fixed (IsBoundedObservable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {α ι : Type} {l : Filter ι} {j : ι → ℕ}
    {V : α → Set (Point 2)} {A : α → ℕ → Set Site} {I : α → ℕ → Finset Site}
    {b : α → ℕ → Recovery.Cut} {Z : ι → Reading} {C δ ε : ℝ}

variable {O : Set (Point 2)} {q : ℕ} {K : ℕ → Finset Site}
    {i k : Fin 3} {r s t d : ι → ℕ} {x y : ι → Site} {a e : ι → ℤ} {P : ι → Pair}
    {B : ℝ}

theorem Covers.pair (hc : Covers h q O) (hq : 0 < q) (hj : Tendsto j l atTop)
    (hk : ∀ᶠ w in l, box (4*(u (j w)/q)-1) ⊆ K (j w))
    (ht : Current.BoundedTwist) (hik : i ≠ k) (hb : 0 < B) (hr : Tendsto r l atTop)
    (ha : ∀ᶠ w in l, a w ≤ e w)
    (hl : ∀ᶠ w in l, Loaded i (a w) (e w) (x w) (y w) (r w) B (P w))
    (hf : ∀ᶠ w in l, Shell.Fits (u (j w)/q) (r w) (d w) (x w) (y w))
    (hs : ∀ᶠ w in l, |(s w:ℤ)-t w| ≤ d w) :
    ByRectangles h l j O (fun w => cluster k (P w) (s w) (t w))
      (fun w => (rim (K (j w)) : Set Site)) := by
  obtain ⟨M,hM,hp⟩ := price ht 2 hb
  refine hc.angular hq hj hk (le_max_left 1 M) ?_ ?_ ?_
  · exact .of_forall fun w => ⟨bounded_cluster ..,fun _ => cluster_nonneg ..⟩
  · filter_upwards [hl,hr.eventually (eventually_gt_atTop 0),hf,hs] with w hw h₁ h₂ h₃
    exact Shell.inside hw h₁ h₂ h₃ k
  filter_upwards [hl,ha,hr.eventually (eventually_gt_atTop 0),hr.eventually hp,hf,hs]
    with w hw h₁ h₂ h₃ h₄ h₅
  have h₀ : Price 2 (r w) B (max 1 M) :=
    fun _ _ _ _ hu hv hx => (h₃ _ _ _ _ hu hv hx).trans (le_max_right ..)
  exact Shell.paid hw hik h₁ h₂ h₀ (hM.le.trans (le_max_right ..)) h₄ h₅

def OnTables (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (k : Fin 3) (P : ι → Pair) (d : ι → ℕ) : Prop :=
  ∀ s t : ι → ℕ, (∀ᶠ w in l, |(s w:ℤ)-t w| ≤ d w) →
    ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ C > (0:ℝ),
      FiniteSquare h U j O (fun w => cluster k (P w) (s w) (t w)) C

theorem Covers.tails (hc : Covers h q O) (hq : 0 < q) (hj : Tendsto j l atTop)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : ∀ᶠ w in l, box (4*(u (j w)/q)-1) ⊆ K (j w))
    (ht : Current.BoundedTwist) (hik : i ≠ k) (hb : 0 < B) (hr : Tendsto r l atTop)
    (ha : ∀ᶠ w in l, a w ≤ e w)
    (hl : ∀ᶠ w in l, Loaded i (a w) (e w) (x w) (y w) (r w) B (P w))
    (hf : ∀ᶠ w in l, Shell.Fits (u (j w)/q) (r w) (d w) (x w) (y w))
    (h₀ : OnTables h l j O k P d) :
    Tails l j K k P d := by
  apply tails_of_tables h hQ hν hS hj
  intro s t hs U hu
  obtain ⟨M,hm,hg⟩ := h₀ s t hs U hu
  exact ⟨O,M,hm,hg,hc.pair hq (hj.mono_left hu) (hk.filter_mono hu) ht hik hb
    (hr.mono_left hu) (ha.filter_mono hu) (hl.filter_mono hu) (hf.filter_mono hu)
    (hs.filter_mono hu)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
