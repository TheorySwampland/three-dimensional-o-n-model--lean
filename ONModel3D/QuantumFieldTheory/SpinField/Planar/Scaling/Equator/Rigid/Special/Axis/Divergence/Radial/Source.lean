module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Strain
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! A functional which kills the smeared real components of a tensor in the
limit also kills the local vectors of its divergence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event)
open Probe (Clock)
open Local (cool spread times lift ahead)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {T : Fin 3 → Fin 3 → ℝ × Plane → E}

/-- A tensor of orbits whose divergence is the one-form. -/
structure Source (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (w : Fin 3 → ℝ × Plane → E)
    (T : Fin 3 → Fin 3 → ℝ × Plane → E) : Prop where
  orbit : ∀ i j, Orbit C V (T i j)
  divergence : ∀ j, ∀ b > (0:ℝ), w j (b,0) = deriv (fun s : ℝ => T 0 j (b+s,0)) 0 +
    ∑ i : Fin 2, deriv (fun s : ℝ => T i.succ j (b,EuclideanSpace.single i s)) 0

/-- The components which are real in Minkowski space. -/
@[expose] def real (T : Fin 3 → Fin 3 → ℝ × Plane → E) (i j : Fin 3) (q : ℝ × Plane) : E :=
  if (i = 0 ↔ j = 0) then T i j q else (-Complex.I) • T i j q

/-- The coordinate directions of events. -/
@[expose] def direction : Fin 3 → Event := Fin.cases ahead side

theorem Orbit.partials {f : ℝ × Plane → E} (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {b : ℝ}
    (hb : 0 < b) : HasDerivAt (fun s : ℝ => f (b+s,0)) (deriv (fun s : ℝ => f (b+s,0)) 0) 0 ∧
      ∀ i : Fin 2, HasDerivAt (fun s : ℝ => f (b,EuclideanSpace.single i s))
        (deriv (fun s : ℝ => f (b,EuclideanSpace.single i s)) 0) 0 := by
  have hd : DifferentiableAt ℝ f (b,0) :=
    ((hf.smooth h hV).contDiffAt (upper_open.mem_nhds (show ((b,0) : ℝ × Plane) ∈ upper from hb))).differentiableAt
      (by simp)
  refine ⟨DifferentiableAt.hasDerivAt ?_,fun i => DifferentiableAt.hasDerivAt ?_⟩
  · have h₁ : DifferentiableAt ℝ (fun s : ℝ => ((b+s,0) : ℝ × Plane)) 0 := by fun_prop
    have h₂ : DifferentiableAt ℝ f ((fun s : ℝ => ((b+s,0) : ℝ × Plane)) 0) := by simpa using hd
    exact h₂.comp (0:ℝ) h₁
  · have h₀ : (fun s : ℝ => ((b,EuclideanSpace.single i s) : ℝ × Plane)) =
        fun s => (b,s • EuclideanSpace.single i 1) := by
      funext s
      refine congrArg (Prod.mk b) ?_
      ext l
      simp [PiLp.single_apply]
    have h₁ : DifferentiableAt ℝ (fun s : ℝ => ((b,EuclideanSpace.single i s) : ℝ × Plane)) 0 := by
      rw [h₀]
      fun_prop
    have h₂ : DifferentiableAt ℝ f ((fun s : ℝ => ((b,EuclideanSpace.single i s) : ℝ × Plane)) 0) := by
      rw [h₀]
      simpa only [zero_smul] using hd
    exact h₂.comp (0:ℝ) h₁

theorem along_comm {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Event) :
    Divergence.along a (Divergence.along b f) = Divergence.along b (Divergence.along a f) := by
  funext p
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  have h (a b : Event) : fderiv ℝ (fun p => fderiv ℝ f p b) p a = fderiv ℝ (fderiv ℝ f) p a b := by
    have h₁ := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp p hd.hasFDerivAt
    exact congrArg (fun L => L a) h₁.fderiv
  have hs : IsSymmSndFDerivAt ℝ f p := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  exact (h a b).trans ((hs a b).trans (h b a).symm)

theorem times_along {f : Event → ℝ} (hf : ContDiff ℝ ∞ f) (a : Event) (j : ℕ) :
    times (Divergence.along a f) j = Divergence.along a (times f j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h (f : Event → ℝ) : times f (j+1) = Divergence.along ahead (times f j) := Function.iterate_succ_apply' _ _ _
    rw [h,h,ih,along_comm (Local.times_smooth hf j)]

/-- The divergence smeared with a test as the tensor smeared with its
derivatives. -/
theorem Source.identity (hs : Source C V w T) (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V)
    {b : ℝ} (hb : 0 < b) {φ : Event → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (e : Event) :
    spread (translate C V) (Divergence.along e φ) (primitive w (b,0)) =
      e.1 • spread (translate C V) (Divergence.along (direction 0) φ) (real T 0 0 (b,0)) +
      ∑ i : Fin 2, e.1 • spread (translate C V) (Divergence.along (direction i.succ) φ) (real T i.succ 0 (b,0)) -
      ∑ j : Fin 2, e.2 j • spread (translate C V) (Divergence.along (direction 0) φ) (real T 0 j.succ (b,0)) +
      ∑ j : Fin 2, ∑ i : Fin 2, e.2 j • spread (translate C V) (Divergence.along (direction i.succ) φ)
        (real T i.succ j.succ (b,0)) := by
  let L := spread (translate C V) φ
  have hLr (c : ℝ) (x : E) : L (c • x) = c • L x := L.map_smul_of_tower c x
  let D₀ (i j : Fin 3) := deriv (fun s : ℝ => T i j (b+s,0)) 0
  let D₁ (i j : Fin 3) (a : Fin 2) := deriv (fun s : ℝ => T i j (b,EuclideanSpace.single a s)) 0
  have hpart (i j : Fin 3) (a : Event) : spread (translate C V) (Divergence.along a φ) (T i j (b,0)) =
      -L (a.1 • (-Complex.I) • D₀ i j + ∑ l, a.2 l • D₁ i j l) := by
    obtain ⟨h₀,h₁⟩ := (hs.orbit i j).partials h hV hb
    exact spread_parts h hV hφ hc a ((hs.orbit i j).translate_derivative h hV hb h₀ h₁ a)
  have hzero (i j : Fin 3) : spread (translate C V) (Divergence.along (direction 0) φ) (T i j (b,0)) =
      -((-Complex.I) • L (D₀ i j)) := by
    rw [hpart]
    change -L ((1:ℝ) • (-Complex.I) • D₀ i j + ∑ l, (0:Plane) l • D₁ i j l) = _
    simp
  have hside (i j : Fin 3) (a : Fin 2) :
      spread (translate C V) (Divergence.along (direction a.succ) φ) (T i j (b,0)) = -L (D₁ i j a) := by
    rw [hpart]
    change -L ((0:ℝ) • (-Complex.I) • D₀ i j + ∑ l, (EuclideanSpace.single a (1:ℝ) : Plane) l • D₁ i j l) = _
    rw [zero_smul,zero_add,Finset.sum_eq_single a (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have hprim : spread (translate C V) (Divergence.along e φ) (primitive w (b,0)) =
      -L (e.1 • (-Complex.I) • w 0 (b,0) + ∑ i, e.2 i • w i.succ (b,0)) := by
    refine spread_parts h hV hφ hc e ((hw.primitive_orbit h hV).translate_derivative h hV hb ?_ ?_ e)
    · exact hw.primitive_time h hV (q := (b,0)) hb
    · intro i
      have h₁ := hw.primitive_side h hV i (q := (b,0)) hb
      simpa only [zero_add] using h₁
  have r₀₀ : real T 0 0 (b,0) = T 0 0 (b,0) := by simp [real]
  have r₁₀ (i : Fin 2) : real T i.succ 0 (b,0) = (-Complex.I) • T i.succ 0 (b,0) := by simp [real]
  have r₀₁ (j : Fin 2) : real T 0 j.succ (b,0) = (-Complex.I) • T 0 j.succ (b,0) := by simp [real]
  have r₁₁ (i j : Fin 2) : real T i.succ j.succ (b,0) = T i.succ j.succ (b,0) := by simp [real]
  have hI (x : E) : (-Complex.I) • ((-Complex.I) • x) = -x := by
    rw [smul_smul]
    simp
  rw [hprim]
  simp only [r₀₀,r₁₀,r₀₁,r₁₁,map_smul,hzero,hside,hs.divergence _ b hb,Fin.sum_univ_two,smul_neg,hI,neg_neg,
    map_add,hLr]
  change -(e.1 • ((-Complex.I) • (L (D₀ 0 0) + (L (D₁ (Fin.succ 0) 0 0) + L (D₁ (Fin.succ 1) 0 1)))) +
    (e.2 0 • (L (D₀ 0 (Fin.succ 0)) + (L (D₁ (Fin.succ 0) (Fin.succ 0) 0) + L (D₁ (Fin.succ 1) (Fin.succ 0) 1))) +
    e.2 1 • (L (D₀ 0 (Fin.succ 1)) + (L (D₁ (Fin.succ 0) (Fin.succ 1) 0) + L (D₁ (Fin.succ 1) (Fin.succ 1) 1))))) = _
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
