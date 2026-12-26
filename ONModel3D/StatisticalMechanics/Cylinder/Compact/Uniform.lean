module

public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Phase

/-! A failure of uniform convergence has a subsequence on which
the tangent coordinates, stabilizer matrices and all Fourier phases
converge simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact

open Filter
open Direction (column north)
open Restriction (H)
open scoped Topology

variable {N : ℕ+} {r : ℕ} {β ρ : ℝ}

theorem extract {M : ℝ} (L : ℕ → ℕ+) (a : ℕ → Rotor.Field N) (h : ℕ → H N)
    (y : ∀ n, Square (L n)) (ha : ∀ n, ‖a n‖ ≤ M) :
    ∃ (x : Rotor.Field N) (g : H N) (τ : Momentum → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 x) ∧ Tendsto (h ∘ φ) atTop (𝓝 g) ∧
      ∀ k, Tendsto (fun n => Fock.translation (y (φ n)) k) atTop (𝓝 (τ k)) := by
  let T := {τ : Momentum → ℂ | ∀ k, τ k ∈ Metric.sphere (0:ℂ) 1}
  have ht : IsCompact T := isCompact_pi_infinite fun _ => isCompact_sphere _ _
  let u (n : ℕ) := (a n, h n, Fock.translation (y n))
  have hu (n) : u n ∈ Metric.closedBall 0 M ×ˢ (Set.univ : Set (H N)) ×ˢ T :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using ha n, Set.mem_univ _,
      fun k => by rw [Metric.mem_sphere, dist_zero_right]; exact Fock.translation_norm _ _⟩
  obtain ⟨⟨x,g,τ⟩, _, φ, hm, he⟩ :=
    ((isCompact_closedBall (0 : Rotor.Field N) M).prod (isCompact_univ.prod ht)).tendsto_subseq hu
  exact ⟨x, g, τ, φ, hm, he.fst_nhds, he.snd_nhds.fst_nhds,
    tendsto_pi_nhds.mp he.snd_nhds.snd_nhds⟩

theorem Input.local_input (hi : Input N β ρ r) (hr : 0 < r) : Local.Input N β ρ r := by
  intro M _ ε hε
  have : Shape.widths.IsCountablyGenerated := by unfold Shape.widths; infer_instance
  by_contra hn
  obtain ⟨L, hL, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hbad
  choose a ha h y he using hbad
  obtain ⟨x, g, τ, φ, hm, hx, hg, hτ⟩ := extract L a h y ha
  have hu := hi (L ∘ φ) (a ∘ φ) (h ∘ φ) (fun n => y (φ n)) x g τ
    (hL.comp hm.tendsto_atTop) hx hg hτ
  have hv := model ρ hr hx hg (L := L ∘ φ) (y := fun n => y (φ n)) hτ
  have hz := (hu.sub hv).norm
  rw [sub_self, norm_zero] at hz
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  exact (he (φ n)).not_gt hn

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact
end
