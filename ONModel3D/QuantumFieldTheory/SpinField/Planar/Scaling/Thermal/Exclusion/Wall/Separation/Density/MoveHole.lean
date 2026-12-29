module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.HoleTail

/-! At a translated terminal position the sheet is in the exterior.
A bounded local replacement of the chamber prediction then detects only
the weak magnetic projection of the exterior reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Shell.Slide (raw upper lower ratioCost)

variable {A : ℕ → Set Site} {K : ℕ → Finset Site} {P : ι → Pair} {D L : ι → Set Site}
    {i k : Fin 3} {n r b : ι → ℕ} {q : ℕ} {s z : ι → ℕ}

structure Opening (h : Realizes ν S p u Q) (A : ℕ → Set Site) (K : ℕ → Finset Site) : Prop where
  shape : ∃ V, Moving V (Window.mesh h) (fun m => (A m)ᶜ)
  inner : ∀ᶠ m in atTop, (K m : Set Site) ⊆ A m
  between : ∃ δ > (0:ℝ), ∀ᶠ m in atTop, ∀ x ∈ (A m)ᶜ, ∀ y ∈ rim (K m),
    δ ≤ (Window.mesh h m).val * ‖x-y‖

/-- Control on the actual prediction of the two points at the rim.
Only their relative displacement enters this bound. -/
def Tails (l : Filter ι) (j : ι → ℕ) (K : ℕ → Finset Site)
    (k : Fin 3) (P : ι → Pair) (b : ι → ℕ) : Prop :=
  ∀ s z : ι → ℕ, (∀ᶠ a in l, |(s a : ℤ) - z a| ≤ b a) →
    ∀ ε > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ a in l,
      (∫ σ, (|predictOld (rim (K (j a))) (cluster k (P a) (s a) (z a)) σ| - M)⁺
        ∂vacuum) < ε

theorem terminal (g : Sheet h l j t I) (F : Decision I)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hw : WeakZero h l j W) (hm : ∀ a, Measurable (W a))
    (hb : ∀ a σ, |W a σ| ≤ 1)
    (hd : ∀ᶠ a in l, DependsOn (W a) (A (j a))ᶜ)
    (ho : Opening h A K) (ht : Tails l j K k P b)
    (hs : ∀ᶠ a in l, |(s a : ℤ) - z a| ≤ b a)
    (hk : ∀ᶠ a in l, DependsOn (cluster k (P a) (s a) (z a)) (K (j a) : Set Site))
    (hL : ∀ᶠ a in l, ∀ x ∈ L a, off k (z a) (v a) + x ∈ (A (j a))ᶜ)
    (hc : ∃ E : Set (Point 2), IsCompact E ∧
      ∀ᶠ a in l, placement h j (fun w => off k (z w) (v w)) a ∈ E) :
    Tendsto (fun a => moved (freeState betaChi) k (P a).Y (shift (v a) (g.score F a))
      (P a).X (W a) (s a) (z a)) l (𝓝 0) := by
  obtain ⟨E,hE,he⟩ := hc
  obtain ⟨δ,hδ,hsep⟩ := ho.between
  obtain ⟨V,hV⟩ := ho.shape
  let Z (a) := cluster k (P a) (s a) (z a)
  let w (a) := off k (z a) (v a)
  let U (a) := shift (w a) (g.score F a)
  have hu (a) : Valid (U a) := shift_valid (g.valid hS F a) _
  have hW : WeakZero h l j (fun a => U a * W a) :=
    weak_moved g F hν hS hj hw hm hb hE he
  have hd' : ∀ᶠ a in l, DependsOn (U a * W a) (A (j a))ᶜ := by
    filter_upwards [hg.decision F,hL,hd] with a ha h₁ h₂
    exact fun _ _ eq => congrArg₂ (· * ·) (shift_on ha h₁ eq) (h₂ eq)
  have hZ : ∀ᶠ a in l, Measurable (Z a) ∧ Integrable (Z a) vacuum ∧
      DependsOn (Z a) (K (j a) : Set Site) := hk.mono fun a h' =>
    ⟨(bounded_cluster ..).1, (bounded_cluster ..).integrable (freeState betaChi),h'⟩
  have hv := hW.exterior (B := fun m => rim (K m)) hQ hν hS hj
    (fun a => (hu a).1.mul (hm a))
    (fun a σ => by
      rw [Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb a σ)).trans ((hu a).abs σ))
    hd' hV hδ hsep (ho.inner.mono fun _ hi => ⟨hi, Set.Subset.rfl⟩) hZ (ht s z hs)
  exact hv.congr fun a => (station k (P a) (s a) (z a) (v a) (g.valid hS F a)
    (show IsBoundedObservable (W a) from ⟨hm a,1,hb a⟩)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
