module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

/-! Entry at the original finite free walls. The single-mirror
comparison is used with two different starting radii and a single
common transfer constant. It also detects decay with no normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Filter MeasureTheory Set Stress.Fixed Curvature
open scoped Topology

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {b : ℝ → ℝ} {T : Template b}
  {t₀ ν₀ B γ : ℝ} {w : Cutoff}

/-- Resolve both physical estimates with the same observable, before
any rate has been selected for the local square estimate. -/
theorem AtStep.inputs {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X}
    {m : X → ℝ} {E : Correction Y F O m b t₀} {H : Identity E w γ}
    (h : AtStep μ T H) (q : AtPeak μ T Y F t₀ E.β E.ν)
    (hd : Shell.Detects μ) (ht : Current.BoundedTwist) :
    ∃ p : Propagation Y F b t₀ E.β E.ν, ∃ W : ℝ, 0 < W ∧ Physical H (fraction p.gain) W := by
  obtain ⟨D⟩ := exists_transfer hd ht
  let p := q.propagation D
  exact ⟨p, comparison D T (fraction p.gain), comparison_pos D T _,
    h.physical D (fraction_pos p.gain_pos)⟩

open Critical NonGaussian Orbit Selection.Speed

variable {S : LatticeFamily} {p : RealTest} {m : FieldLaw 2 → ℝ} {O : Set (FieldLaw 2)}

/-- For a three-component divergence it suffices to propagate a
component maximizing the free prediction at the terminal wall. The
component can change at every time. -/
theorem component (V : ℝ → Fin 3 → Observable) {A : ℝ} (hA : 3 ≤ A)
    (hv : ∀ᶠ t in atTop, ∀ i, IsBoundedObservable (V t i))
    (hl : ∀ r > 0, ∀ᶠ t in atTop, ∀ i, DependsOn (V t i) (box (initial r t) : Set Site))
    (hb : ∀ᶠ t in atTop, b t ≤ ∑ i, prediction (V t i) (terminal t)) :
    ∃ T : Template b, T.A = A ∧ ∀ t, ∃ i, T.X t = V t i := by
  choose j _ hj using fun t => Finset.univ.exists_max_image
    (fun i : Fin 3 => prediction (V t i) (terminal t)) Finset.univ_nonempty
  refine ⟨⟨fun t => V t (j t), A, lt_of_lt_of_le (by norm_num) hA,
    hv.mono (fun t h => h (j t)), fun r hr => (hl r hr).mono (fun t h => h (j t)),
    ?_⟩, rfl, fun t => ⟨j t, rfl⟩⟩
  filter_upwards [hb] with t ht
  refine ht.trans ((Finset.sum_le_sum (hj t)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right hA (prediction_nonneg _ _)

/-- On the probe trajectory, the remaining hypotheses refer to the
local chart and the three kinds of mirror data. In particular the
terminal prediction need not be assumed to vanish at a fixed law
or to have a lower bound at a peak. -/
theorem probe (hμ : IsFreeBoundaryState betaChi μ) (hS : IsRawField S) (hp : p ≠ 0)
    (hd : Shell.Detects μ) (ht : Current.BoundedTwist)
    (hO : ∀ P ∈ fixed (clusterLaws μ S p) (timeAct p), O ∈ 𝓝 P)
    (a : Chart (law μ S (probeUnit μ S p) ∘ spacing)
      (fixed (clusterLaws μ S p) (timeAct p)) O m)
    (hβ : a.β < 1) (h₀ : 0 < ν₀)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hf : AtFixed μ T (law μ S (probeUnit μ S p) ∘ spacing)
      (fixed (clusterLaws μ S p) (timeAct p)))
    (q : AtPeak μ T (law μ S (probeUnit μ S p) ∘ spacing)
      (fixed (clusterLaws μ S p) (timeAct p)) t₀ a.β ν₀)
    (M : Exchange.Motion a w (hf.signal hd hb hB) (probe_shift hμ hS hp) h₀)
    (hs : AtStep μ T M.identity) :
    ∃ U : Set (FieldLaw 2), IsOpen U ∧ fixed (clusterLaws μ S p) (timeAct p) ⊆ U ∧ U ⊆ O ∧
      Nondecreasing (law μ S (probeUnit μ S p) ∘ spacing) (fixed (clusterLaws μ S p) (timeAct p)) U m ∧
      (clusterLaws μ S p ⊆ fixed (clusterLaws μ S p) (timeAct p) →
        ∀ η ℓ : ℝ, 0 < η → 0 < ℓ → Envelope (exponential b t₀ η) ℓ) := by
  obtain ⟨p', W, hW, h⟩ := hs.inputs q hd ht
  exact h.stepLimit.probe_tail hμ hS hp (Law.fixed_compact hμ hS hp) hO hβ p' hW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
