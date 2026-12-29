module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.ProbeRefinement

/-! The compact physical probes are inside the moving sampled windows
before the operator limits are taken. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

variable {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ}
  {s : ℝ} {D A B L R : Set ℂ}

/-- The strict interior supports survive a moving lattice radius. -/
theorem inner_window (hx : Tendsto x U (𝓝 s)) (hL : Window L) (hR : Window R)
    (hD : closure D ⊆ ball 0 (exp s)) (hA : closure A ⊆ L) (hB : closure B ⊆ R) :
    ∀ᶠ i in U, ∀ n,
      test t ω B i n ⊆ test t ω R i n ∧ test t ω (D ∪ A) i n ⊆ joint t x ω L i n := by
  have hc : IsCompact (closure D) := (isBounded_ball.subset (subset_closure.trans hD)).isCompact_closure
  have hk : ∃ k : ℝ, k < exp s ∧ ∀ z ∈ D, ‖z‖ ≤ k := by
    rcases (closure D).eq_empty_or_nonempty with h | h
    · exact ⟨0,exp_pos _,fun z hz => (by simpa [h] using subset_closure hz : False).elim⟩
    obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn h continuous_norm.continuousOn
    exact ⟨‖z‖,by simpa only [mem_ball,dist_zero_right] using hD hz,
      fun _ hz' => hm (subset_closure hz')⟩
  obtain ⟨k,hks,hkb⟩ := hk
  filter_upwards [hx.rexp.eventually_const_lt hks] with i hi
  intro n
  let N := exp (t i)
  have hN : 0 < N := exp_pos _
  refine ⟨sites_mono (hR.magnify hN).bounded (Set.image_mono (subset_closure.trans hB)) (ω i),?_⟩
  have hb := (isBounded_ball (x := (0:ℂ)) (r := N*exp (x i))).union (hL.magnify hN).bounded
  refine sites_mono hb ?_ (ω i)
  rintro _ ⟨z,hz,rfl⟩
  rcases hz with hz | hz
  · left
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hN.le]
    exact mul_lt_mul_of_pos_left ((hkb z hz).trans_lt hi) hN
  exact Or.inr ⟨z,hA (subset_closure hz),rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
