module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Offset

/-! Cluster two fixed separated words with an inverse distance bound. The radius and both separated prices are fixed before the translation is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open Spatial
variable {L : ℕ} {Z : Point 2}
variable {p : Fin l → Label} {c : Fin l → Fin 2} [f.NeBot]

omit [f.NeBot] in
theorem scale_estimate (hK : 0 < K) (hL : 0 < L) (i : ℕ)
    (hZ : 8*(L:ℝ) < ‖Z‖) (hz : ‖Z‖/2 * (2:ℝ)^i < dist (0:Site) d) :
    ((4*(L*2^i):ℕ):ℝ) ≤ dist (0:Site) d ∧
      K * ((4*(L*2^i):ℕ):ℝ) / dist (0:Site) d ≤ K * (8*(L:ℝ)) / ‖Z‖ := by
  have hp : 0 < ‖Z‖ := lt_of_le_of_lt (by positivity) hZ
  push_cast
  refine ⟨by nlinarith only [hz,mul_lt_mul_of_pos_right hZ (by positivity : (0:ℝ)<2^i)],?_⟩
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hz.le).trans_eq ?_
  field_simp
  norm_num

theorem bound (h : Limit.Joint ν η f v) (q : Fin k → Label) (b : Fin k → Fin 2)
    (p : Fin l → Label) (c : Fin l → Fin 2) (hx : Function.Injective X)
    (hy : Function.Injective Y) :
    ∃ M B : ℝ, ∀ Z : Point 2, M < ‖Z‖ →
      |Cartesian.limit ν f v (Fin.append q p) (Fin.append b c)
        (Fin.append X (fun j => Z + Y j)) -
        Cartesian.limit ν f v q b X * Cartesian.limit ν f v p c Y| ≤ B / ‖Z‖ := by
  obtain ⟨L,hL,hX,hY⟩ := ((eventually_gt_atTop (0:ℕ)).and ((large X).and (large Y))).exists
  obtain ⟨t,ht,ht',hg,hg'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds zero_lt_one).and ((clear_small hx).and (clear_small hy))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨C,hC,hc⟩ := priced h ht ht'.le q b
  obtain ⟨D,hD,hd⟩ := priced h ht ht'.le p c
  obtain ⟨K,hK,he⟩ := Prediction.estimate (Spin 2)
  refine ⟨8*L,K*(8*L)*Real.sqrt (C*D),fun Z hZ => ?_⟩
  have hu := Cartesian.moving h (u := id) tendsto_id q b hx (lift_index h.grows X)
  have hw := Cartesian.moving h (u := id) tendsto_id p c
    (show Function.Injective (fun j => Z + Y j) from fun _ _ ht => hy (add_left_cancel ht))
    (translated h.grows Y Z)
  rw [Half.move h _ _ hy] at hw
  have hxy := Cartesian.moving h (u := id) tendsto_id (Fin.append q p) (Fin.append b c)
    (separate hx hy hX hY hZ) (together h.grows X Y Z)
  apply le_of_tendsto (hxy.sub (hu.mul hw)).abs
  filter_upwards [hc,hd,fits h.grows hg hX,fits h.grows hg' hY,distant h.grows hZ]
    with n h₁ h₂ hx' hy' hz
  let d := index (v n) Z
  obtain ⟨h₃,h₄⟩ := scale_estimate hK hL (v n) hZ hz
  have hh := hy'.isometry (isometry_add_left d)
  rw [add_zero] at hh
  have hl : t*(2:ℝ)^v n ≤ ((L*2^(v n):ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (ht'.le.trans (by exact_mod_cast hL)) (by positivity)
  exact (estimate h.free hK he hx' hh (by positivity) hl h₃ hC hD h₁ h₂).trans
    ((mul_le_mul_of_nonneg_right h₄ (Real.sqrt_nonneg _)).trans_eq (by ring))

theorem cluster (h : Limit.Joint ν η f v) (q : Fin k → Label) (b : Fin k → Fin 2)
    (p : Fin l → Label) (c : Fin l → Fin 2) (hx : Function.Injective X)
    (hy : Function.Injective Y) {β : Type*} {g : Filter β} {Z : β → Point 2}
    (hz : Tendsto (fun a => ‖Z a‖) g atTop) :
    Tendsto (fun a => Cartesian.limit ν f v (Fin.append q p) (Fin.append b c)
      (Fin.append X (fun j => Z a + Y j))) g
      (𝓝 (Cartesian.limit ν f v q b X * Cartesian.limit ν f v p c Y)) := by
  obtain ⟨M,B,hb⟩ := bound h q b p c hx hy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ((tendsto_const_nhds (x := B)).div_atTop hz)
  filter_upwards [hz.eventually (eventually_gt_atTop M)] with a ha
  rw [Real.norm_eq_abs]
  exact hb _ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
