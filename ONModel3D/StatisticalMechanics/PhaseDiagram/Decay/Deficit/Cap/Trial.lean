module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Density
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Center
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Project
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Posterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Mirror

/-! One test and its report tree. The static estimate at a node covers centers
at that node and its children. This also treats a jump on the last step of a piece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report

variable {N : ℕ+} {S : Finset Site} {K r : ℕ}

/-- One segment of one order of a screened experiment. -/
structure Trial (N : ℕ+) (S : Finset Site) (K r : ℕ) where
  i : Fin N
  j : Fin N
  two : 2 ≤ N.val
  ne : i ≠ j
  ν : ProbabilityMeasure (SpinConfiguration N)
  A : ℝ
  L : ℕ
  R : ℕ
  Rpos : 0 < R
  slab : ∀ x : ↥S, 0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ)
  p : ℤ
  P : Protocol ↥S K
  start : ℕ
  stop : ℕ
  seg : start ≤ stop
  last : stop < K
  ζ : Record K → SpinConfiguration N → ℝ
  indicator : ∀ ξ ω, ζ ξ ω = 0 ∨ ζ ξ ω = 1
  meas : ∀ ξ, Measurable (ζ ξ)
  g : ℕ → Record K → SpinConfiguration N → ℝ
  keep : Keeping P (signal i j S) (fun _ : Unit => ζ) g

namespace Trial

variable (T : Trial N S K r)

abbrev μ := T.ν.toMeasure
abbrev q := signal T.i T.j S
abbrev Q := scaled T.i T.j T.ν T.R S
abbrev G := T.g K
abbrev E := center T.P T.q T.μ T.G
abbrev pi (k : ℕ) := T.P.cond T.q T.μ k T.G
abbrev position (e : Fin r) (I : Set ↥S) := slots T.A T.R T.p e I
abbrev M (e : Fin r) (I : Set ↥S) (B : Finset (Fin r)) :=
  low T.P T.q T.μ T.G T.Q (T.position e I) B
abbrev Z (E : (SpinConfiguration N → ℝ) → ℝ) (e : Fin r) (I : Set ↥S) (B : Finset (Fin r)) :=
  table T.A T.L T.R T.p T.Q E (T.position e I) B
abbrev gramAt {n : Type} (k : ℕ) (ξ : Record K) (X : n → SpinConfiguration N → ℝ) :=
  frame T.P T.q T.μ T.ζ k ξ X
abbrev lostAt {n : Type} (k : ℕ) (ξ : Record K) (X : n → SpinConfiguration N → ℝ) :=
  frame T.P T.q T.μ (loss T.g k) (k+1) ξ X

theorem sig : Signal T.q := signal_amp T.two T.ne S
theorem reg : Regular T.q T.μ := T.sig.regular T.μ
abbrev tree := T.P.tree T.reg

theorem tame (x : ↥S) : Ladder.Walk.Tame T.μ (T.Q x) := tame_scaled T.two T.ne T.R S x

theorem ζpos (ξ ω) : 0 ≤ T.ζ ξ ω := (indicator_mem T.indicator ξ ω).1
theorem ζint (ξ) : Integrable (T.ζ ξ) T.μ := indicator_integrable T.indicator T.meas ξ

theorem loss_pos (k : ℕ) (ξ ω) : 0 ≤ loss T.g k ξ ω :=
  sub_nonneg.mpr (T.keep.anti k (k+1) ξ ω k.le_succ)

theorem loss_int (k : ℕ) (ξ) : Integrable (loss T.g k ξ) T.μ :=
  (indicator_integrable (T.keep.indicator k) (T.keep.measurable k) ξ).sub
    (indicator_integrable (T.keep.indicator (k+1)) (T.keep.measurable (k+1)) ξ)

theorem tame_Z (E : (SpinConfiguration N → ℝ) → ℝ) (e : Fin r) (I : Set ↥S)
    (B : Finset (Fin r)) (x : ↥B → ↥S) : Ladder.Walk.Tame T.μ (T.Z E e I B x) := by
  unfold Z table
  rw [third_reindex E x]
  exact (Ladder.Walk.Tame.const _).mul (Ladder.Walk.tame_third T.tame E _)

theorem knowE (k : ℕ) : T.tree.Known k (T.E k) := center_known _ _ _ _ _

/-- Eligibility from the cap statement. -/
def Good (k : ℕ) (ξ : Record K) : Prop :=
  1/2 ≤ T.pi k ξ ∧ LowSmall (T.E k ξ) T.Q T.p T.R r T.A

theorem knowGood (k : ℕ) : T.tree.Known k (T.Good k) := fun ξ η h => by
  have he : T.pi k ξ = T.pi k η := T.P.known_cond ξ η h
  rw [Good,Good,he,T.knowE k ξ η h]

/-- The center used for the loss can be the child center. -/
def BoundAt (k : ℕ) (ξ : Record K) : Prop :=
  ∀ l, k ≤ l → l ≤ k+1 → ∀ η, Same k ξ η → T.Good l η →
    ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/T.R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r),
    Schatten.norm (7/2) (T.gramAt k ξ (T.Z (T.E l η) e (band S t u T.R) B)) ^ (1/2 : ℝ) ≤
      (r:ℝ) ^ (0.37 * (r:ℝ)) * factor e (u ^ (1/50 : ℝ)) B

theorem knowBoundAt (k : ℕ) : T.tree.Known k (T.BoundAt k) := by
  have h₁ (ξ η) (h : Same k ξ η) (hb : T.BoundAt k ξ) : T.BoundAt k η := by
    intro l hl hl' z he hg e t u hu hv B
    unfold gramAt
    rw [← frame_known h]
    exact hb l hl hl' z (h.trans he) hg e t u hu hv B
  exact fun ξ η h => propext ⟨h₁ ξ η h,h₁ η ξ (Same.symm h)⟩

theorem boundAt_of_high (k : ℕ) (ξ : Record K)
    (h : ∀ h, Density T.P T.q T.μ k ξ T.ζ h →
      let E := denseMean T.P T.q T.μ k ξ h
      LowSmall E T.Q T.p T.R r T.A →
      ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/T.R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r),
        Schatten.norm (7/2) (T.gramAt k ξ (T.Z E e (band S t u T.R) B)) ^ (1/2 : ℝ) ≤
          (r:ℝ) ^ (0.37 * (r:ℝ)) * factor e (u ^ (1/50 : ℝ)) B) :
    T.BoundAt k ξ := by
  intro l hl hl' η hη hg e t u hu hv B
  obtain ⟨a,ha,ha'⟩ := parent_density (P := T.P) (ξ := η) (G := T.G) (ζ := T.ζ) T.sig T.reg (T.keep.indicator K) (T.keep.measurable K)
    T.indicator T.meas (T.keep.pass ()) hl hl' hg.1
  have had : Density T.P T.q T.μ k ξ T.ζ a := by
    refine ⟨ha.measurable,ha.range,?_,fun F hF hF' => ?_⟩
    · rw [T.P.known_cond _ _ hη]
      exact ha.mass
    rw [T.P.known_cond _ _ hη,T.P.known_cond _ _ hη]
    exact ha.below F hF hF'
  have he (F) (hF : Ladder.Walk.Tame T.μ F) : denseMean T.P T.q T.μ k ξ a F = T.E l η F := by
    rw [denseMean,T.P.known_cond _ _ hη,T.P.known_cond _ _ hη]
    exact ha' F hF
  have ht := h a had (lowSmall_congr T.tame he hg.2) e t u hu hv B
  have hZ : T.Z (denseMean T.P T.q T.μ k ξ a) e (band S t u T.R) B =
      T.Z (T.E l η) e (band S t u T.R) B := by
    funext x ω
    rw [Z,Z,table,table,third_eq T.tame he]
  rw [hZ] at ht
  exact ht

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
