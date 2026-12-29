module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.InnerMargin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Disjoint inner patches in one finite free layer. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

variable {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ}
  {s : ℝ} {L R : Set ℂ}

theorem fit_inner (hx : Tendsto x U (𝓝 s)) (hL : Window L) (hR : Window R)
    (hd : Disjoint (closure R) (closedBall 0 (exp s) ∪ closure L)) :
    Light.Fitted U (test t ω R) (center t x ω) (joint t x ω L) := by
  obtain ⟨hD,hRL⟩ := disjoint_union_right.mp hd
  have hDR : closedBall (0:ℂ) (exp s) ⊆ (closure R)ᶜ :=
    fun _ hz h => Set.disjoint_left.mp hD h hz
  obtain ⟨d,hd',hDR'⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open
    isClosed_closure.isOpen_compl hDR
  rw [cthickening_closedBall hd'.le (exp_pos s).le] at hDR'
  filter_upwards [hx.rexp.eventually_lt_const (by linarith only [hd'] : exp s < d+exp s)] with i hi
  let N := exp (t i)
  have hN : 0 < N := exp_pos _
  have hWN := hR.magnify hN
  have hWL := hL.magnify hN
  have hWB := window_ball (0:ℂ) (N*exp (x i))
  have hD' : Disjoint (magnify N R) (ball 0 (N*exp (x i))) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ hb
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hN.le] at hb
    have hz' : ‖z‖ < exp (x i) := (mul_lt_mul_iff_right₀ hN).mp hb
    exact hDR' (mem_closedBall.mpr (by simpa only [dist_zero_right] using (hz'.trans hi).le))
      (subset_closure hz)
  have hRL' : Disjoint (magnify N R) (magnify N L) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have he' : w = z := (smul_right_injective ℂ hN.ne') he
    exact Set.disjoint_left.mp hRL (subset_closure hz) (subset_closure (he' ▸ hw))
  filter_upwards [Plane.Limit.eventually_layer (test t ω R i 0),
    Plane.Limit.eventually_layer (center t x ω i 0),Plane.Limit.eventually_layer (joint t x ω L i 0)]
      with n h₁ h₂ h₃
  exact ⟨sites_disjoint hWN hWB hD' (ω i),
    sites_disjoint hWN (hWB.union hWL) (disjoint_union_right.mpr ⟨hD',hRL'⟩) (ω i),h₁,h₂,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
