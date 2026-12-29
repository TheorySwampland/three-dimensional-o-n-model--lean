module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Digit

/-! Resolve the two-sided label approximation into a finite sum over
its exterior alphabet. Only the exterior indicators have to retain
their magnetic limits in the separated coefficient formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic

open MeasureTheory Critical Filter UniqueCFT.Entropy
open Loop.Time.Light
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Square)
open Entry (Head Rim head rim observe)
open Redraw (flag)
open Rows (Digits Strong)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

section Fixed

variable {A C B D : Finset Sweep.Site} (hAC : A ⊆ C) (hCB : C ⊆ B)
    (hBD : B ⊆ D) (k : ℕ) {K H : ℕ} (l : Pattern (block k C) → Fin K)
    (w : Pattern (block k (D \ A)) → Fin H) (c : Fin K → Fin H → ℝ)

def left (j : Fin H) (v : Head A C k) : ℂ :=
  (c (l ((Mutual.subsetSplit (Equator.Plane.block_mono (le_refl k) hAC)).symm v)) j : ℂ)

def right (j : Fin H) (u : Rim A C k) (s : Rim C B k × Rim B D k) : ℝ :=
  flag j (w (Wave.restrictBits (Equator.Plane.block_sdiff k D A).subset
    (Sites.exteriorWord hAC hCB hBD k u s.1 s.2)))

def splitValue : Inner.Signal (Pattern (block k A)) (Rim A C k) (Rim C B k) (Rim B D k) :=
  separated (left hAC k l c) (fun j u s => (right hAC hCB hBD k w j u s : ℂ))

theorem left_bound (hc : ∀ i j, 0 ≤ c i j ∧ c i j ≤ 1) (j : Fin H) (v : Head A C k) :
    ‖left hAC k l c j v‖ ≤ 1 := by
  unfold left
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc _ _).1]
  exact (hc _ _).2

theorem right_read (j : Fin H) (σ : Config) :
    right hAC hCB hBD k w j (rim A C k σ) (Sites.outside C B D k σ) =
      flag j (w (observe (block k (D \ A)) σ)) := by
  unfold right Sites.outside
  rw [Sites.exteriorWord_read]
  rfl

private theorem select_value (f : Fin H → ℂ) (i : Fin H) :
    ∑ j, f j * (flag j i : ℂ) = f i := by
  rw [Finset.sum_eq_single i]
  · simp [flag]
  · intro j _ hj
    simp [flag,Ne.symm hj]
  · simp

theorem split_bound (hc : ∀ i j, 0 ≤ c i j ∧ c i j ≤ 1)
    (v : Head A C k) (s : Rim C B k × Rim B D k) :
    ‖splitValue hAC hCB hBD k l w c v s‖ ≤ 1 := by
  unfold splitValue separated right
  rw [select_value]
  exact left_bound hAC k l c hc _ _

theorem split_read (σ : Config) :
    splitValue hAC hCB hBD k l w c (head A C k σ) (Sites.outside C B D k σ) =
      (c (l (observe (block k C) σ)) (w (observe (block k (D \ A)) σ)) : ℂ) := by
  let e := Mutual.subsetSplit (Equator.Plane.block_mono (le_refl k) hAC)
  unfold splitValue separated
  simp only [show (head A C k σ).2 = rim A C k σ from rfl, right_read]
  rw [select_value]
  unfold left
  change (c (l (e.symm (e (observe (block k C) σ)))) _ : ℂ) = _
  rw [e.symm_apply_apply]

theorem split_error (ν : ProbabilityMeasure Config) {I : Type} [DecidableEq I]
    (b : Head B D k → I) (i : I) {δ : ℝ}
    (h : (∫ σ, (flag i (b (head B D k σ)) - c (l (observe (block k C) σ))
      (w (observe (block k (D \ A)) σ))) ^ 2 ∂ν.toMeasure) ≤ δ) :
    (∫ σ, ‖Sites.signal hAC hCB k b i (head A C k σ) (Sites.outside C B D k σ) -
      splitValue hAC hCB hBD k l w c (head A C k σ) (Sites.outside C B D k σ)‖ ^ 2
        ∂ν.toMeasure) ≤ δ := by
  simpa only [Sites.signal_read,split_read,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] using h

end Fixed

theorem right_signal {Ξ ι : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    (hg : MeasurePreserving g ρ μ.toMeasure)
    {j : ι → ℕ} {V : Ultrafilter ι} (hj : Tendsto j V atTop)
    {A C B D : Rows.Sites} (hAC : ∀ n, A n ⊆ C n) (hCB : ∀ n, C n ⊆ B n)
    (hBD : ∀ n, B n ⊆ D n) (k : ℕ → ℕ) {H : ℕ}
    (w : ∀ n, Pattern (block (k n) (D n \ A n)) → Fin H)
    {L : Field 2 → Fin H} (hL : Measurable L)
    (hs : ∀ i, Square ρ (fun n x => flag i (w n (observe (block (k n) (D n \ A n)) (π n x))))
      (fun x => flag i (L (g x)))) (i : Fin H) :
    Multiply.Signal ρ μ π g j V (fun p σ =>
      let n := j p
      right (hAC n) (hCB n) (hBD n) (k n) (w n) i
        (rim (A n) (C n) (k n) σ) (Sites.outside (C n) (B n) (D n) (k n) σ)) := by
  let f (n : ℕ) := flag i ∘ w n ∘ observe (block (k n) (D n \ A n))
  have hm (n : ℕ) : Measurable (f n) :=
    (measurable_of_countable (flag i ∘ w n)).comp (Entry.measurable_observe _)
  have hmem : MemLp (flag i ∘ L) 2 μ.toMeasure :=
    MemLp.of_bound ((measurable_of_countable (flag i)).comp hL).aestronglyMeasurable 1
      (.of_forall fun φ => by simp only [Function.comp_apply,flag]; split_ifs <;> simp)
  have hz := Scalar.of_square (π := π) (b := f) hg hj hmem (hs i)
  have h : Multiply.Signal ρ μ π g j V (fun p => f (j p)) :=
    Multiply.Signal.unit (fun p => hm (j p))
      (fun _ _ => by unfold f; simp only [Function.comp_apply,flag]; split_ifs <;> simp) hz
  convert h using 1
  funext p σ
  exact right_read (hAC (j p)) (hCB (j p)) (hBD (j p)) (k (j p)) (w (j p)) i σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
end
