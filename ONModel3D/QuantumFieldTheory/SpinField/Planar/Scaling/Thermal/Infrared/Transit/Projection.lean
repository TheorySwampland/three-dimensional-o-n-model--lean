module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Determinant

/-! Eliminate the packet coefficient in a determinant before
passing to the continuum. The auxiliary site and the tested exterior
use a common active state at each mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation Stress.Fusion
open Collision.Ring (spinUnit factor link Stack)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open Bond (price)
open scoped Topology

open Collision.Odd (Target)
open Stress.Fusion.Odd (shrink sites sites_length packet cost normalized reference residual
  aggregate_residual distinct separation eventual_close many)
open Stress.Fusion.Fold (anchor one value)

variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν z K Δ c u)

include h in
private theorem pivot :
    reading K c [] [anchor] = 0 ∧ reading K c [0] [anchor] = 1 := by
  refine ⟨h.unbalanced (by simp) (by simp),?_⟩
  rw [h.pair Fold.anchor_ne.symm]
  norm_num [powerKernel,Critical.Interaction.radius,anchor,Fin.sum_univ_three,Pi.single_apply]

include h in
private theorem cancel {H D : ℝ} {d : ℕ}
    (hs : (0 :: (P ++ N)).Nodup) (ha : (A ++ B).Nodup) (he : A.length = B.length + 1)
    (hD : 0 < D) (hsep : ∀ x ∈ A, ∀ y ∈ B, D < dist x y) (hH : 0 < H)
    (ht : ∀ᶠ k in atTop, Target k H H d (P.map (index k)) (N.map (index k)))
    (ht' : ∀ᶠ k in atTop, Target k H H d ([].map (index k)) ([anchor].map (index k)))
    (hd : A.length + B.length + P.length + N.length + 4 ≤ d) :
    Tendsto (fun s => one (reading K c) Δ H [] [anchor] *
        normalized (reading K c) Δ H D P N A B s -
      one (reading K c) Δ H P N * normalized (reading K c) Δ H D [] [anchor] A B s)
        (𝓝[>] 0) (𝓝 0) := by
  have ht₀ : (0 :: ([] ++ [anchor])).Nodup := by simp [Fold.anchor_ne.symm]
  let L := one (reading K c) Δ H P N
  let M := one (reading K c) Δ H [] [anchor]
  let R := max |L| |M| + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos ((abs_nonneg _).trans
    (le_max_left _ _)) one_pos
  have hL : |L| ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hM : |M| ≤ R := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * R) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,hstep⟩ := project_packet h.control d hH hR hδ
  obtain ⟨a,ha₀,ha'⟩ := h.uniform hs H hη
  obtain ⟨b,hb₀,hb'⟩ := h.uniform ht₀ H hη
  obtain ⟨r,J,hr,hJ⟩ := hstep _ (lt_min ha₀ hb₀)
  filter_upwards [distinct ha hs,distinct ha ht₀,eventual_close hr hD hsep] with s hs₁ hs₂ hclose
  obtain ⟨h₁,h₂,h₃⟩ := hclose
  have hm := ((h.packet_limit hs₁ H D).const_mul M).sub ((h.packet_limit hs₂ H D).const_mul L)
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (le_of_tendsto hm.abs (b := 2*R*δ) ?_) ?_
  · filter_upwards [ht.filter_mono h.late,ht'.filter_mono h.late,ha',hb',hJ le_rfl h₁ h₂,
      h₃.filter_mono h.late] with k hp hq hx hy hj hz
    have ep : Cluster.Entry (ν k) z (price Δ h.late) H R (min a b) η H d k
        (P.map (index k)) (N.map (index k)) L :=
      ⟨hp,hL,fun p h' => hx p (h'.trans (min_le_left _ _))⟩
    have eq : Cluster.Entry (ν k) z (price Δ h.late) H R (min a b) η H d k
        ([].map (index k)) ([anchor].map (index k)) M :=
      ⟨hq,hM,fun p h' => hy p (h'.trans (min_le_right _ _))⟩
    have hlen : (sites k s A).length = (sites k s B).length + 1 := by
      simpa only [sites_length] using he
    exact Stress.Fusion.Odd.determinant_le hL hM
      (hj ep hz hlen (by rw [sites_length,List.length_map]; omega)
        (by rw [sites_length,List.length_map]; omega))
      (hj eq hz hlen (by simp only [sites_length,List.length_map,List.length_nil]; omega)
        (by simp only [sites_length,List.length_map,List.length_cons,List.length_nil]; omega))
  unfold δ
  rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity : 2 * R ≠ 0)]
  exact half_lt_self hε

include h in
private theorem aggregate (hs : (0 :: (P ++ N)).Nodup) (ha : (A ++ B).Nodup)
    (he : A.length = B.length + 1) :
    Tendsto (fun s => Fold.aggregate (reading K c) (residual (reading K c) Δ A B s) P N)
      (𝓝[>] 0) (𝓝 0) := by
  let d := A.length + B.length + P.length + N.length + 4
  have hh : (0 :: ([] ++ [anchor])).Nodup := by simp [Fold.anchor_ne.symm]
  have ht := Fold.eventual_target hs (d := d) (by unfold d; omega)
  have ht' := Fold.eventual_target hh (d := d)
    (by simp only [List.length_nil,List.length_cons,d]; omega)
  obtain ⟨H,hH,h₁,h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.and ht')).exists
  obtain ⟨D,hD,hsep⟩ := separation ha
  have hl := (h.cancel hs ha he hD hsep hH h₁ h₂ le_rfl).const_mul
    (2^(P.length+N.length)*2*factor Δ H^(N.length+1)*factor Δ D^B.length*cost B.length)
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hp : 0 < s := hs'
  have hf : factor Δ (s * D) = (s ^ (2 * Δ))⁻¹ * factor Δ D := by
    rw [factor,Real.mul_rpow hp.le hD.le,factor,neg_mul,Real.rpow_neg hp.le]
  have hm : many (reading K c) [] [anchor] A B s = reference (reading K c) A B s / 2 :=
    Fold.value_singleton h.vacuum h.pivot.1 (shrink s A) (shrink s B)
  have hz := (Ring.factor_pos Δ hH).ne'
  have hx := (Ring.factor_pos Δ hD).ne'
  have hc := (Stress.Fusion.Odd.cost_pos B.length).ne'
  rw [aggregate_residual,one,one,normalized,normalized,hm,
    Fold.value_singleton h.vacuum h.pivot.1,List.nil_append,h.pivot.2]
  simp only [hf,mul_pow,inv_pow,List.length_cons,List.length_nil,pow_succ]
  field_simp

include h in
theorem difference (hs : (0 :: (P ++ N)).Nodup) (ha : (A ++ B).Nodup)
    (he : A.length = B.length + 1) :
    Tendsto (fun s => residual (reading K c) Δ A B s P N) (𝓝[>] 0) (𝓝 0) :=
  Fold.unpack h.vacuum (F := residual (reading K c) Δ A B)
    (fun _ _ hr => h.aggregate hr ha he) hs

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
