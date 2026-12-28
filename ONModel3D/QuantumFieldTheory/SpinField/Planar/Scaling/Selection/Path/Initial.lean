module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.AnyOrder
import Mathlib.Tactic.Linarith

/-! Uniform initial data and a common domain for the polynomial evaluations.
The magnetic tables are projected from one strong space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set Residue Meet
open scoped Topology

variable {ι X E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {S : ReferenceData X E V U T} {l : Filter ι} {A : Operator E T}
    {Y : ι → FormalMultilinearSeries ℝ E V} {C R : ℝ}

def initial (S : ReferenceData X E V U T) (z : V) (r : ℝ) : T r :=
  S.R r (S.L z)

theorem initial_bound (z : V) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖initial S z r‖ ≤ ‖z‖ := by
  have h := (S.R r).le_of_opNorm_le_of_le (S.rows r hr).1
    (S.L.le_of_opNorm_le_of_le S.contract (le_refl ‖z‖))
  rwa [one_mul, one_mul] at h

/-- Shift the original ball once, uniformly in the actual visit. -/
theorem initial_reserve (hC : 0 ≤ C) (hR : 0 < R)
    (J : Scale.Reserve A (initial S (S.Z 0)) C R)
    (hb : ∀ r ∈ Ioc (-1 : ℝ) 0, ‖S.R r‖ ≤ 1)
    (hp : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r, (J.project r s).comp (S.R s) = S.R r)
    (ht : Tendsto (fun i => origin (Y i)) l (𝓝 (S.Z 0))) :
    ∀ᶠ i in l, Nonempty (Scale.Reserve A (initial S (origin (Y i))) (C * (1 + R)) (R / 2)) := by
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (half_pos hR))] with i hi
  rw [dist_eq_norm] at hi
  refine J.shift hC hR ?_ ?_
  · intro r hr
    have hl : ‖S.R r‖ ≤ 1 := by
      rcases le_or_gt r 0 with h | h
      · exact hb _ ⟨hr.1, h⟩
      exact (S.rows _ ⟨h, hr.2⟩).1
    unfold initial
    rw [← map_sub, ← map_sub]
    simpa only [one_mul] using (S.R r).le_of_opNorm_le_of_le hl
      (S.L.le_of_opNorm_le_of_le S.contract hi.le)
  intro r hr s hs
  exact congrArg (fun L : U →L[ℝ] T r => L (S.L (origin (Y i)))) (hp r hr s hs)

/-- Shrink the displacement ball once for the whole family, before
choosing the control path. -/
theorem uniform_compatible (hA : ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible A z)
    (hY : BoundedCoeff l Y) (ht : Tendsto (fun i => origin (Y i)) l (𝓝 (S.Z 0))) (k : ℕ) :
    ∃ δ > (0 : ℝ), ∀ᶠ i in l, ∀ x : E, ‖x‖ < δ → S.Compatible A ((Y i).partialSum (k+1) x) := by
  have hσ : Tendsto Prod.fst (l ×ˢ 𝓝 (0 : E)) l := tendsto_fst
  have hu : Tendsto (fun p : ι × E => ‖p.2‖) (l ×ˢ 𝓝 (0 : E)) (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_snd (f := l) (g := 𝓝 (0 : E))).norm
  have he := (centered_jet (bounded_reindex hY hσ) tendsto_snd k).trans_tendsto hu
  have hy := (ht.comp hσ).add he
  rw [add_zero] at hy
  have hy' : Tendsto (fun p : ι × E => (Y p.1).partialSum (k+1) p.2)
      (l ×ˢ 𝓝 (0 : E)) (𝓝 (S.Z 0)) :=
    hy.congr fun p => (partialSum_split (Y p.1) k p.2).symm
  obtain ⟨a, ha, b, hb, hstep⟩ := eventually_prod_iff.mp (hy'.eventually hA)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ha] with i hi x hx
  exact hstep hi (hball x (by rwa [Metric.mem_ball, dist_zero_right]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
