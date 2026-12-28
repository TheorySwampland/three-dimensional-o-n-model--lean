module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Controlled
import Mathlib.Tactic.Positivity

/-! Exact short trajectories from every nearby actual table. First fix
the degrees and obtain a common cutoff. Only after that choice do we
quantify over the absolutely continuous controls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set Residue
open scoped Topology ENNReal

variable {ι X E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)] [∀ r, CompleteSpace (T r)]
    {S : ReferenceData X E V U T} {l : Filter ι} {A : Operator E T}
    {Y : ι → FormalMultilinearSeries ℝ E V} {g : ι → FormalMultilinearSeries ℝ E E}
    {w : ι → ℝ} {C R : ℝ}
    {p : FormalMultilinearSeries ℝ V (E →L[ℝ] U)}
    {b : FormalMultilinearSeries ℝ V (E →L[ℝ] E)} {R₁ R₂ : ℝ≥0∞}

/-- The exact solution and both polynomial errors. The input is a reserve
at one fixed table, a neighborhood of compatible projections and the
coefficient congruences. No solution or error bound on a path is assumed. -/
theorem controlled_of_coefficients (hC : 0 < C) (hR : 0 < R) (hA : A.Bounds C)
    (J : Scale.Reserve A (initial S (S.Z 0)) C R)
    (hb : ∀ r ∈ Ioc (-1 : ℝ) 0, ‖S.R r‖ ≤ 1)
    (hp : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r, (J.project r s).comp (S.R s) = S.R r)
    (ha : ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible A z)
    (hW : HasFPowerSeriesOnBall S.W p (S.Z 0) R₁)
    (hD : HasFPowerSeriesOnBall S.D b (S.Z 0) R₂)
    (hY : Meet.BoundedCoeff l Y) (hu : Tendsto (fun i => origin (Y i)) l (𝓝 (S.Z 0)))
    (hg : Meet.BoundedCoeff l g)
    (hm : Meet.Multiple l w (fun i => (S.L.compFormalMultilinearSeries (Y i)).derivSeries -
      substitute p (S.Z 0) (Y i)) g)
    (hm' : Meet.Multiple l w (fun i => (g i).derivSeries - substitute b (S.Z 0) (Y i)) g)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ w i)
    (hz : Tendsto (fun i => origin (g i)) l (𝓝 0)) (k N : ℕ) :
    ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ i in l, ∀ v : ℝ → E,
      v 0 = 0 → AbsolutelyContinuousOnInterval v 0 1 → Travel.length (deriv v) < δ →
      ∃ (Z : ∀ r, ℝ → T r) (d : ℝ → E),
        A.Solves (deriv v) Z d ∧ (∀ r ∈ Ioc (0 : ℝ) 1, Z r 0 = initial S (origin (Y i)) r) ∧
        d 0 = origin (g i) ∧ ContinuousOn d (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖initial S ((Y i).partialSum (k+2) (v t)) 1 - Z 1 t‖ +
            ‖(g i).partialSum (k+2) (v t) - d t‖ ≤
              K * Travel.cost (deriv v) (fun y => ‖d y‖) (k+1) (w i ^ N) := by
  have hC' : C ≤ C * (1 + R) :=
    le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hR.le)
  obtain ⟨a, hs⟩ := Scale.Small.choose (hC.trans_le hC') (half_pos hR)
  obtain ⟨K, hK, ε, hε, he⟩ :=
    short_of_coefficients hA hW hD hY hu hg hm hm' hw hn hz k N
  obtain ⟨σ, hσ, hj⟩ := uniform_compatible ha hY hu (k+1)
  have hi := initial_reserve hC.le hR J hb hp hu
  refine ⟨20 * K, by positivity, min a (min ε σ), lt_min hs.positive (lt_min hε hσ), ?_⟩
  filter_upwards [hi, he, hj] with i hi' he' hj' v h₀ hv hl
  obtain ⟨J'⟩ := hi'
  obtain ⟨hl', hl''⟩ := lt_min_iff.mp hl
  obtain ⟨hε', hσ'⟩ := lt_min_iff.mp hl''
  have ht := Travel.of_ac h₀ hv
  have hc (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) : S.Compatible A ((Y i).partialSum (k+2) (v t)) :=
    hj' _ ((ht.bound ht').trans_lt hσ')
  have hsol := trajectory_solution (g i) J' ht hs hl' (hA.mono hC') hc
  have hshort := he' _ (trajectory_evaluation S A (Y i) (g i) (k+1) v a) hsol hε'
  let Z := Scale.limit A (initial S (origin (Y i))) (deriv v) a
  refine ⟨Z, Scale.feedback A Z (deriv v) (origin (g i)), J'.solves ht hs hl' _,
    fun _ hr => J'.start ht hs hl' hr, by simp [Scale.feedback],
    J'.feedback_continuous ht hs hl' (hA.mono hC') _, ?_⟩
  exact fun _ ht' => hshort.compare ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
