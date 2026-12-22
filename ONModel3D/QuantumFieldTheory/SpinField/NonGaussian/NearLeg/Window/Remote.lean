module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Average

/-! The two volumes cancel. Only the power Z^(1/m) is carried from the
bounds at shorter distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Bridge Threshold Bridge.Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D m : ℕ} {ρ Z K c : ℝ}

private theorem cancel_volumes {A B N L W H s : ℝ} (hc : 0 < c) (hk : 0 < K)
    (hs : 0 < s) (hN : 0 < N) (hA : c*s ≤ A) (hB : B ≤ 160^3*N)
    (hw : 0 < W) (h : A * (N * (H-L)) ≤ B * (K*s*W)) :
    H ≤ L + (160^3*K/c) * W := by
  have hp : 0 < A := (mul_pos hc hs).trans_le hA
  rw [add_comm,← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ hN
  apply le_of_mul_le_mul_left _ hp
  exact h.trans <| calc
    _ ≤ 160^3*N * (K*s*W) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = c*s * (N * (160^3*K/c * W)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

theorem remote_bound (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    (hfirst : ∀ {j : ℕ} {R : Finset Site} {b : Site} {H Y : ℝ},
      R ⊆ box (2^j) → 0 < H → twoPoint ν b ≤ H → 1 ≤ Y → Input ν ρ j b R (Y*H) →
      ∑ x ∈ R, visitMoment ν x b ≤ K * Y^(1/(m:ℝ)) * ((2:ℝ)^j)^3 * width ν ρ j * H)
    (hc : 0 < c) (hi : 5 ≤ i) {S : Finset Site} (hS : c * ((2:ℝ)^i)^3 ≤ S.card)
    (hs : ∀ y ∈ S, Inner i y) (hZ : 1 ≤ Z) (ih : ∀ j < i, Control ν ρ j Z)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) {u v : Site} (hu : (2:ℝ)^i ≤ ‖u‖)
    (hv : Directed D v) :
    fourPoint ν 0 0 u v ≤ (32 * 32^ρ * factor + (160^3*K*factor/c) * Z^(1/(m:ℝ))) *
      boxDensity ν D * width ν ρ i := by
  have hf := factor_pos
  have hx := boxDensity_pos hν hD
  have hw := width_pos hν ρ i
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hsub : S ⊆ box (2^i) := by
    intro x hx'
    rw [Critical.mem_box_norm,Nat.cast_pow,Nat.cast_two]
    linarith only [(hs x hx').2,norm_nonneg x]
  have ha := Finset.sum_le_sum (s := S) (fun y hy =>
    endpoint_sum hν hi hD hd ρ hu hv (hs y hy))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at ha
  let V := K * Z^(1/(m:ℝ))
  have hb : (S.card:ℝ) * ((Fintype.card (Offset D):ℝ) *
      (fourPoint ν 0 0 u v - 4 * loss ν ρ i D)) ≤
      (annulus D).card * (V * ((2:ℝ)^i)^3 * (width ν ρ i * (factor * boxDensity ν D))) := by
    refine ha.trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbo := mem_annulus.mp hb
    rw [← mul_assoc _ (width ν ρ i)]
    exact hfirst hsub (mul_pos hf hx) (point_near hν hD (by linarith only [hbo.1,norm_nonneg b]))
      hZ (window_input hν hZ ih hd hbo hs)
  have hn : 0 < (Fintype.card (Offset D):ℝ) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    positivity
  refine (cancel_volumes hc (show 0 < V from by unfold V; positivity)
    (by positivity) hn hS (card_annulus D) (by positivity) hb).trans_eq ?_
  unfold V loss
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
