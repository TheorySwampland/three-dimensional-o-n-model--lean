module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from all sequences of deep steps of vanishing rate to
a single positive rate threshold and a uniform bound. The test
can be chosen separately for each derivative order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Peak Peak.Curvature Peak.Wall
open Primitive (Control Family)
open Rigid.Special.Source (visit_primitive)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (outer Ward TraceBound)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : State} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {h s d : ℝ}

def atSample (ν : State) (V : ℝ → Fin 3 → Observable) (X : ℝ → ℝ → ℝ → Observable)
    (z : Sample) (ρ : ℝ) : Frame :=
  ⟨ν,z.j,ρ,X z.L z.R z.j,V z.j⟩

def Calibrated (ν : State) (V : ℝ → Fin 3 → Observable) (X : ℝ → ℝ → ℝ → Observable)
    (j : ℝ → ℝ) (z : Sample) (a : ℝ) : Prop :=
  ∀ s, |s| ≤ 1 → (∀ ρ, |(atSample ν V X z ρ).coefficient 1 s| ≤ a) ∧
    |smooth ν (deriv (deriv j)) (z.j+s) / 2| ≤ a

theorem calibrated_uniform {j : ℝ → ℝ}
    (h : ∀ z : ℕ → Sample, (∀ i, Sample.Valid E (z i)) →
      Tendsto (Sample.depth ∘ z) atTop atTop → Tendsto (Sample.ν ∘ z) atTop (𝓝 0) →
      ∃ C > (0:ℝ), ∀ᶠ i in Ultrafilter.of (atTop : Filter ℕ),
        Calibrated ν V X j (z i) (C*Sample.size E (z i))) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∃ N : ℝ, ∀ y : Sample, Sample.Valid E y →
      N ≤ y.depth → y.ν ≤ δ → Calibrated ν V X j y (C*Sample.size E y) := by
  by_contra! hh
  have bad (i : ℕ) := hh ((i:ℝ)+1) (by positivity) (1/((i:ℝ)+1)) (by positivity) i
  choose z hz ht hv hf using bad
  have ht' : Tendsto (Sample.depth ∘ z) atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hv' : Tendsto (Sample.ν ∘ z) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hz i).1.1.le) hv tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C,_,hc⟩ := h z hz ht' hv'
  obtain ⟨i,hi,hci⟩ := (hc.and ((tendsto_natCast_atTop_atTop
    (R := ℝ)).eventually_ge_atTop C |>.filter_mono (Ultrafilter.of_le _))).exists
  have hp := mul_le_mul_of_nonneg_right (hci.trans (le_add_of_nonneg_right one_pos.le))
    (hz i).size_pos.le
  exact hf i fun s hs => ⟨fun ρ => ((hi s hs).1 ρ).trans hp,((hi s hs).2).trans hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
end
