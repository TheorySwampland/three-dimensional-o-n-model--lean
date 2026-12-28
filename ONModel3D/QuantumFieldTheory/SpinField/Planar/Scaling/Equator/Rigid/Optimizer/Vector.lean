module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite-tip trials in a fixed Hilbert space. One unweighted trial
with a common allowance suffices for the floor. The polynomial trials
are taken for each fixed angle separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Filter Set Real Polynomial
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def tip (Y a c : ℝ) := (a + Y) / c - a

def leading (E Y a c : ℝ) := a * tip Y a c * E / ((a + Y) / c)

def reading (A : ℝ → ℝ → ClosedSubmodule ℝ H) (ξ : ℝ → H) (a b : ℝ) := form (A a b) (ξ a)

def Common (A : ℝ → ℝ → ClosedSubmodule ℝ H) (ξ : ℝ → H) (E N Y : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ a in atTop, ∀ c ∈ Ioo (0 : ℝ) 1,
    Half.Shifted (A a (tip Y a c)) (ξ a) N (leading E Y a c) 0 B (fun _ => 0) (fun _ => 0)

def VectorTests (A : ℝ → ℝ → ClosedSubmodule ℝ H) (ξ : ℝ → H) (E N Y : ℝ)
    (F P : ℝ → ℝ) (s M : ℝ) : Prop :=
  ∀ c ∈ Ioo (0 : ℝ) 1, ∀ (t b : ℝ) (p q v : ℝ[X]), q.coeff 0 = 0 → v.coeff 0 = 0 →
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop,
      Half.Shifted (A a (tip Y a c)) (ξ a) N (leading E Y a c)
        ((t * v.coeff 1 * P s - q.coeff 1) / 4) ε
        (lowerExcess F s c b p v M t) (upperExcess F P s c b p q v M t)

variable {A : ℝ → ℝ → ClosedSubmodule ℝ H} {ξ : ℝ → H} {E N Y s M : ℝ} {F P : ℝ → ℝ}

theorem Common.floor (h : Common A ξ E N Y) (hn : 0 < N) :
    Floor (deviation (reading A ξ) E N Y) := by
  obtain ⟨B, hb⟩ := h
  have he : Half.Excess (fun _ => 0) (fun _ => 0) :=
    ⟨rfl, continuousOn_const, contDiffAt_const, continuousOn_const, rfl, rfl⟩
  refine ⟨0 - B - (totalCost (fun _ => 0) (fun _ => 0) + B * Half.allowance) / (2*π),
    hb.mono fun a ha c hc => ?_⟩
  exact (ha c hc).lower hn he

theorem VectorTests.variations (h : VectorTests A ξ E N Y F P s M)
    (hn : 0 < N) (hf : Density F) (h₂ : ContDiff ℝ 2 F) (hP : Band P) :
    Variations (deviation (reading A ξ) E N Y) F P s M := by
  intro c hc t b p q v hq hv
  have he := excess hf h₂ hP hc hv s b p q M t
  have hr : response F P s c b p q v M t =
      (t * v.coeff 1 * P s - q.coeff 1) / 4 -
        expense F P s c b p q v M t / (2*π) := by
    rw [response]
    field_simp
    ring
  rw [hr]
  exact Half.below (z := ξ) (a := fun a => A a (tip Y a c)) (w := fun a => leading E Y a c)
    hn he (fun _ => rfl) (h c hc t b p q v hq hv)

theorem VectorTests.tests (h : VectorTests A ξ E N Y F P s M)
    (hn : 0 < N) (hf : Density F) (h₂ : ContDiff ℝ 2 F) (hP : Band P)
    (hM : ∀ x, |P x| ≤ M) :
    Tests (deviation (reading A ξ) E N Y) F P s :=
  (h.variations hn hf h₂ hP).tests hf h₂ hP hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
