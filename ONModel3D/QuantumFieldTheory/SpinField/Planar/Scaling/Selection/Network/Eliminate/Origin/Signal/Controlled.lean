module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Powers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Smoothing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Gap (pairing pairing_wall)
open Gap.Report (signal signal_continuous average average_bounded Test window)
open Equator.Rigid (axialUnit)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m : ℕ} {B M K R : ℝ}
    {r s : ℕ → ℕ} {u : ℕ → Fin m → Site → SpinSpace 2} {noise : ProbabilityMeasure ℝ}
    {X : ∀ i, Wall.Test (r i)}

private theorem outside {I : ℕ} {s : ℕ}
    (hs : ∀ x ∈ window 256 s, x ∉ box (8 * I))
    {α : Type*} (u : Fin m → Site → SpinSpace 2) (F : (Fin m → ℝ) → α) :
    DependsOn (F ∘ signal 256 s u) {x | x ∉ box (I - 1)} := by
  intro σ τ h
  refine congrArg F (funext fun i => Finset.sum_congr rfl fun x hx => ?_)
  have hw : x ∉ box (I-1) := fun he => hs _ hx (Cut.box_subset (by omega) he)
  rw [h x hw]

private theorem moment_wall (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ᶠ i in atTop, ∀ x ∈ window 256 (s i), x ∉ box (8 * r i))
    (h : MomentBound ν (fun i => (X i).val) (fun i => signal 256 (s i) (u i)) B) :
    MomentBound ν (fun i => gibbsAverage (box (r i - 1)) (X i).val)
      (fun i => signal 256 (s i) (u i)) B := by
  intro d ε hε
  filter_upwards [hs,h d ε hε] with i hi hh a
  let F (x : Fin m → ℝ) := ∑ j, a j * monomial j x
  have hf : Continuous F := continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetProd _ fun _ _ => continuous_apply _)
  have hb : IsBoundedObservable (F ∘ signal 256 (s i) (u i)) :=
    .of_continuous (hf.comp (signal_continuous ..))
  have he := pairing_wall hν (X i).property.1 hb (outside hi (u i) F)
  exact (congrArg abs he.symm).trans_le (hh a)

def Controlled (ν : ProbabilityMeasure Ω) (X : ℕ → Observable) (s : ℕ → ℕ)
    (noise : ProbabilityMeasure ℝ) (u : ℕ → Fin m → Site → SpinSpace 2) (B : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ w : (Fin m → ℝ) → ℝ, Test w 1 →
    |pairing ν (X i) (average 256 (s i) noise (u i) w)| ≤
      B * Cube.l2 ν.toMeasure (average 256 (s i) noise (u i) w) + ε

/-- Fitting the moments of the true wall prediction controls every
bounded Borel function of the full noisy table. -/
theorem controlled {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop) (X : ∀ i, Wall.Test (r i))
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (hu : ∀ᶠ i in atTop, ∀ j x, x ∈ window 256 (s i) →
      ‖u i j x‖ ≤ K * ((a i).val ^ 3 * (axialUnit hν (a i)).val))
    (hw : ∀ᶠ i in atTop, ∀ x ∈ window 256 (s i),
      x ∉ box (8 * r i) ∧ ‖position (a i) x‖ ≤ R)
    (hn : noise.toMeasure ≪ volume) (hB : 0 ≤ B)
    (h : MomentBound ν (fun i => (X i).val) (fun i => signal 256 (s i) (u i)) B) :
    Controlled ν (fun i => (X i).val) s noise u (2*B) := by
  let P i := gibbsAverage (box (r i-1)) (X i).val
  have hP (i) : IsBoundedObservable (P i) := (X i).property.1.gibbsAverage _
  have hh := hw.mono fun _ hi x hx => (hi x hx).1
  have hY (i) : Continuous (signal 256 (s i) (u i)) := signal_continuous ..
  obtain ⟨Z,hZ,hc,hz⟩ := powers hP hY hB (moment_wall hν hh h)
  obtain ⟨hp',hq⟩ := pressure hν hS hp ha hl hr X hx u s hu hw
  intro ε hε
  have hg := smoothing hP hY hZ (mul_nonneg zero_le_two hB) hc hp' hq hz hn hε
  filter_upwards [hh,hg] with i hi hi' w hwt
  rw [pairing_wall hν (X i).property.1 (average_bounded _ _ _ _ hwt)
    (outside hi (u i) (Gap.Report.smooth noise w))]
  exact hi' w hwt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end
