module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Scale
import Mathlib.Tactic.Linarith

/-! Construction of the actual corrected potential from the pointwise
curvature profile on a finite logarithmic visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Signal on the real axis. The vanishing test is required only at
the time of convergence to a fixed law, with no separate offset. -/
structure Signal (Y : ℝ → X) (F : Set X) (b : ℝ → ℝ) (t₀ B : ℝ) : Prop where
  nonneg : ∀ s ≥ t₀, 0 ≤ b s
  bound : ∀ s ≥ t₀, b s ≤ B
  vanish : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) → Tendsto (b ∘ t) atTop (𝓝 0)

/-- At a fixed law, a convergent real offset does not change the limit. -/
def FixedShift (Y : ℝ → X) (F : Set X) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∀ (u : ℕ → ℝ) (d : ℝ), Tendsto u atTop (𝓝 d) →
      Tendsto (fun i => Y (t i + u i)) atTop (𝓝 P)

/-- The measured profile is the sum of the magnetic, primitive, and
endpoint displacement terms. Its fixed-curvature limit already has
the spherical interpretation at the fixed law. -/
structure Chart (Y : ℝ → X) (F O : Set X) (m : X → ℝ) where
  β : ℝ
  γ : ℝ
  T : ℝ
  D : ℝ
  C : ℝ
  profile : ℝ → ℝ → ℕ → ℝ → ℝ
  sphere : X → ℝ → ℝ
  power : 0 < β
  rate : 0 < γ
  estimate : ∀ (L R : ℝ), T ≤ L → (∀ s ∈ Icc L R, Y s ∈ O) →
    ∀ j : ℕ, D ≤ (j : ℝ) - L → D ≤ R - j →
      Controlled C (γ * scale β L R j) (profile L R j)
  pointwise : ∀ (t : ℕ → ℕ) (L R : ℕ → ℝ) (P : X), P ∈ F →
    Tendsto L atTop atTop → (∀ᶠ i in atTop, ∀ s ∈ Icc (L i) (R i), Y s ∈ O) →
    Tendsto (fun i => (t i : ℝ) - L i) atTop atTop →
    Tendsto (fun i => R i - (t i : ℝ)) atTop atTop →
    Tendsto (fun i => Y (t i)) atTop (𝓝 P) →
    ∀ s > 0, Tendsto (fun i => profile (L i) (R i) (t i) s) atTop (𝓝 (sphere P s))
  finite : ∀ P ∈ F, HasPart (sphere P) (-m P)

variable {Y : ℝ → X} {F O : Set X} {m : X → ℝ} {b : ℝ → ℝ} {t₀ B ν : ℝ}

theorem Signal.shift (h : Signal Y F b t₀ B) (hs : FixedShift Y F)
    (t : ℕ → ℕ) (P : X) (hp : P ∈ F) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun i => Y (t i)) atTop (𝓝 P)) (u : ℕ → ℝ)
    (hu : ∃ A : ℝ, ∀ i, |u i| ≤ A) :
    Tendsto (fun i => b ((t i : ℝ) + u i)) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := hu
  have ht' : Tendsto (fun i => (t i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have ht'' : Tendsto (fun i => (t i : ℝ) + u i) atTop atTop :=
    tendsto_atTop_mono (fun i => add_le_add_right (abs_le.mp (hA i)).1 _)
      (tendsto_atTop_add_const_right atTop (-A) ht')
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨d, _, l, hl, hd⟩ := isCompact_Icc.tendsto_subseq (x := u ∘ k)
    (fun i => abs_le.mp (hA (k i)))
  have hkl := hk.comp hl.tendsto_atTop
  refine ⟨l, h.vanish _ (ht''.comp hkl) P hp ?_⟩
  exact hs _ (ht'.comp hkl) P hp (hY.comp hkl) _ d hd

namespace Chart

def value (A : Chart Y F O m) (w : Cutoff) (L R : ℝ) (j : ℕ) : ℝ :=
  -w.reading (A.γ * scale A.β L R j) (A.profile L R j)

theorem tendsto_value (A : Chart Y F O m) (w : Cutoff) (t : ℕ → ℕ) (L R : ℕ → ℝ)
    (P : X) (hp : P ∈ F) (hL : Tendsto L atTop atTop)
    (hO : ∀ᶠ i in atTop, ∀ s ∈ Icc (L i) (R i), Y s ∈ O)
    (hl : Tendsto (fun i => (t i : ℝ) - L i) atTop atTop)
    (hr : Tendsto (fun i => R i - (t i : ℝ)) atTop atTop)
    (hY : Tendsto (fun i => Y (t i)) atTop (𝓝 P)) :
    Tendsto (fun i => A.value w (L i) (R i) (t i)) atTop (𝓝 (m P)) := by
  have ht : Tendsto (fun i => (t i : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop ((hl.eventually_ge_atTop 0).mono fun _ hi => sub_nonneg.mp hi) hL
  have hx := (tendsto_scale A.power ht hl hr).const_mul_atTop A.rate
  have hb : ∀ᶠ i in atTop, Controlled A.C (A.γ * scale A.β (L i) (R i) (t i))
      (A.profile (L i) (R i) (t i)) := by
    filter_upwards [hO, hL.eventually_ge_atTop A.T, hl.eventually_ge_atTop A.D,
      hr.eventually_ge_atTop A.D] with i hi hT h₁ h₂
    exact A.estimate _ _ hT hi _ h₁ h₂
  simpa only [value, neg_neg] using
    (w.tendsto hx hb (A.pointwise t L R P hp hL hO hl hr hY) (A.finite P hp)).neg

/-- The potential is evaluated on the chart belonging to the time
of the reading. Its bound and fixed-endpoint limit are consequences
of the curvature estimates. -/
def correction (A : Chart Y F O m) (w : Cutoff) (h : Signal Y F b t₀ B)
    (hs : FixedShift Y F) (hν : 0 < ν) : Correction Y F O m b t₀ where
  β := A.β
  ν := ν
  B := B
  M := (w.bounded A.C).choose
  T := A.T
  D := A.D
  G := A.value w
  power := A.power
  rate := hν
  nonneg := h.nonneg
  bound := h.bound
  vanish := h.shift hs
  bounded L R hL hO j hl hr := by
    rw [value, abs_neg]
    exact (w.bounded A.C).choose_spec _ _ (A.estimate L R hL hO j hl hr)
  value := A.tendsto_value w

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
