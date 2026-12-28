module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Speed

/-! Choose the signed tolerance first. Then fix one small rate for the
step, and only afterwards shrink the neighborhood for peak propagation.
The corrected values on the resulting visits are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O U K : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ ν T D C : ℝ}

/-- Restrict the domain of the correction and update its reference
rate. The actual values are independent of the normalizing denominator. -/
def Correction.restrict (E : Correction Y F O m b t₀) (hU : U ⊆ O) (hν : 0 < ν)
    (hT : E.T ≤ T) (hD : E.D ≤ D) : Correction Y F U m b t₀ where
  β := E.β
  ν := ν
  B := E.B
  M := E.M
  T := T
  D := D
  G := E.G
  power := E.power
  rate := hν
  nonneg := E.nonneg
  bound := E.bound
  vanish := E.vanish
  bounded L R hL hO j hj hj' :=
    E.bounded L R (hT.trans hL) (fun s hs => hU (hO s hs)) j (hD.trans hj) (hD.trans hj')
  value t L R P hP hL hO :=
    E.value t L R P hP hL (hO.mono fun _ hi s hs => hU (hi s hs))

variable {E : Correction Y F O m b t₀}

/-- Simultaneous choice of an open neighborhood, a positive rate and
late interior thresholds. The two different extractions supplying the
width and the signed coefficient are never interchanged. -/
theorem StepLimit.visit (p : Propagation Y F b t₀ E.β E.ν)
    (h : StepLimit E (fraction p.gain) C) (hC : 0 < C)
    (hβ : E.β < 1) (d : Gauge F) (hc : Trajectory Y K) (hO : ∀ P ∈ F, O ∈ 𝓝 P) :
    ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ U ⊆ O ∧
      ∃ E' : Correction Y F U m b t₀, E'.G = E.G ∧ E'.β = E.β ∧ E'.ν ≤ E.ν ∧
        Step E' p.gain (stepGain (fraction p.gain) C) := by
  have hg := stepGain_pos (fraction_pos p.gain_pos) hC
  obtain ⟨U₁, hu₁, hf₁, T₁, δ, hδ, hs⟩ := h.uniform p.gain_pos hC d hc (tolerance_pos hg)
  let ν := min (min δ E.ν) 1
  have hν : 0 < ν := lt_min (lt_min hδ E.rate) one_pos
  have hν₀ : ν ≤ E.ν := (min_le_left _ _).trans (min_le_right _ _)
  have hν₁ : ν ≤ 1 := min_le_right _ _
  have hνδ : ν ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨U₂, hu₂, hf₂, T₂, hw⟩ := p.uniform d hc E.nonneg ⟨hν, hν₀⟩ hν₁
  obtain ⟨T₃, he⟩ := eventually_atTop.mp (eventually_slow E.power hβ hν)
  let U := interior O ∩ U₁ ∩ U₂
  have hup : U ⊆ O := fun _ hu => interior_subset hu.1.1
  have hfp : F ⊆ U := fun P hP =>
    ⟨⟨mem_interior_iff_mem_nhds.mpr (hO _ hP), hf₁ hP⟩, hf₂ hP⟩
  let T := max (max 0 E.T) (max T₁ (max T₂ T₃))
  let D := max 0 (max E.D T₁)
  have ht : E.T ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hd : E.D ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have ht₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have ht₂ : T₂ ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht₃ : T₃ ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht₀ : 0 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hd₀ : 0 ≤ D := le_max_left _ _
  have hd₁ : T₁ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U, (isOpen_interior.inter hu₁).inter hu₂, hfp, hup, E.restrict hup hν ht hd,
    rfl, rfl, hν₀, p.gain_pos, hg, hν₁, hd₀, fun L hL => he L (ht₃.trans hL),
    fun L R hL hu => hw L R (ht₂.trans hL) (fun s hmem => (hu s hmem).2), ?_⟩
  intro L R hL hu j hj hj'
  have hsl : L ≤ j := sub_nonneg.mp (hd₀.trans hj)
  have hsr : (j : ℝ) ≤ R := by
    have h' := sub_nonneg.mp (hd₀.trans hj')
    exact (Nat.cast_le.mpr (Nat.le_succ j)).trans h'
  exact hs ⟨ν, L, R, j⟩ ⟨⟨hν, hν₀⟩, hν₁, ht₀.trans hL, ht.trans hL,
    fun s hmem => hup (hu s hmem)⟩
    (le_min (ht₁.trans hL) (le_min (hd₁.trans hj) (hd₁.trans hj'))) hνδ
    (hu j ⟨hsl, hsr⟩).1.2

/-- Both consequences on one neighborhood of the fixed fields. The
conclusion on the entire tail is used once all cluster fields are fixed. -/
theorem StepLimit.consequences (p : Propagation Y F b t₀ E.β E.ν)
    (h : StepLimit E (fraction p.gain) C) (hC : 0 < C)
    (hβ : E.β < 1) (d : Gauge F) (hc : Trajectory Y K) (hO : ∀ P ∈ F, O ∈ 𝓝 P) :
    ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ U ⊆ O ∧ Nondecreasing Y F U m ∧
      ((∀ᶠ t in atTop, Y t ∈ U) → ∀ η ℓ : ℝ, 0 < η → 0 < ℓ →
        Envelope (exponential b t₀ η) ℓ) := by
  obtain ⟨U, hu, hfu, huo, E', _, _, _, hs⟩ := h.visit p hC hβ d hc hO
  exact ⟨U, hu, hfu, huo, hs.increment.nondecreasing, fun ht _ _ => hs.increment.envelope ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
