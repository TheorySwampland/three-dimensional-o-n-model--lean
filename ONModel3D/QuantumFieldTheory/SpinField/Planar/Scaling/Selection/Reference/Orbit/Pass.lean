module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Perturb
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Pass the moving rows to a stationary nonlinear pencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Trajectory Meet.Green Meet.Resolvent
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ}

variable {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {ρ K : ℝ} {M : Mode L R P ρ K}
    {z w : ℤ → H}

variable {p : ℤ → FormalMultilinearSeries ℝ X H}
    {Q : FormalMultilinearSeries ℝ (H × H) G}

variable {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence H)} {δ : ι → ℝ} {n : ι → ℕ}
    {U V : ι → ℤ → H →L[ℝ] G}

theorem operator (hn : Tendsto n l atTop) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (i : ℤ) : Tendsto (fun s => U s i) l (𝓝 L) ∧ Tendsto (fun s => V s i) l (𝓝 R) := by
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in l, dist (V s i) R + dist (U s i) L < ε := by
    filter_upwards [hn.eventually_ge_atTop i.natAbs,he,hd.eventually_lt_const hε] with s ht hs hδ
    rw [dist_comm,dist_comm (U s i),dist_eq_norm,dist_eq_norm]
    exact (hs.2 i (member.mpr ht)).trans_lt hδ
  exact ⟨Metric.tendsto_nhds.mpr fun ε hε => (h ε hε).mono fun s hs =>
    lt_of_le_of_lt (le_add_of_nonneg_left dist_nonneg) hs,
    Metric.tendsto_nhds.mpr fun ε hε => (h ε hε).mono fun s hs =>
      lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg) hs⟩

theorem pass [l.NeBot] (hn : Tendsto n l atTop) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (hq : Growth l q) (hQ : ∀ i, Converges l (fun s => q s i) Q)
    (hr : Growth l (fun s => layer (r s)))
    (hp : ∀ i, Converges l (fun s => layer (r s) i) (p i))
    (ht : ∀ i, ∀ᶠ s in l, ∀ k v, observation (U s) (V s) i (r s k v) =
      (q s i).comp (adjacent (r s) i) k v) :
    Solves L R Q p := by
  refine ⟨growth hr hp,fun i k v => ?_⟩
  obtain ⟨hu,hv⟩ := operator hn hd he i
  have hc : Continuous (fun x : (H →L[ℝ] G) × H => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have ha := ((hc.tendsto _).comp (hv.prodMk_nhds (hp (i+1) k v))).sub
    ((hc.tendsto _).comp (hu.prodMk_nhds (hp i k v)))
  refine tendsto_nhds_unique ?_ ((paired hp i).comp (hQ i) (hq.fixed i) k v)
  refine ha.congr' ?_
  filter_upwards [ht i] with s hs
  exact hs k v

/-- Time homogeneity is needed only for the limits of fixed nonlinear
columns. Differences of nearby visits can be tested before taking limits. -/
theorem homogeneous [l.NeBot] (hq : Growth l q)
    (h : ∀ k v, ∃ x, Tendsto (fun s => q s 0 k v) l (𝓝 x))
    (ht : ∀ i k v, Tendsto (fun s => q s i k v - q s 0 k v) l (𝓝 0)) :
    ∃ Q, ∀ i, Converges l (fun s => q s i) Q := by
  obtain ⟨Q,hQ⟩ := limits (hq.fixed 0) h
  refine ⟨Q,fun i k v => ?_⟩
  simpa only [zero_add,sub_add_cancel] using (ht i k v).add (hQ k v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
