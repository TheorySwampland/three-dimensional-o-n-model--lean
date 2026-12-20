module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutMatrix
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Row

/-! Continuity on the ordered charts in os/angular.md after (6).
All three suffix directions use the same cut and both mirror norms are
controlled before either the nearby configuration or radius is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set
open scoped Topology InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry
   IsUnitBumpAt isUnitBumpAt_unitBumpTest)

variable {N : ℕ+} {M : MomentFamily N} {μ : FieldLaw N} {K : Kernel N}

private theorem block_dist {n : ℕ} {x y : Config 2 n} {δ : ℝ}
    (hy : y ∈ ball x δ) {m : ℕ} (hm : radius m ≤ δ)
    (w v : Point 2) (hv : ‖v‖ = δ) (j : Fin n) :
    dist (y j + (w + v)) (x j + w) + radius m ≤ 3*δ := by
  have he : dist (w + v) w = δ := by simpa using hv
  have h := (dist_add_add_le (y j) (w+v) (x j) w).trans
    (add_le_add ((dist_le_pi_dist y x j).trans (mem_ball.mp hy).le) he.le)
  linarith

private theorem cut_difference {n : ℕ} (a : Fin n → Fin N) (m : ℕ) (y : Config 2 n)
    (S : Set (Fin n)) (i j : Fin 3) (h : Reflected M (coordinateFieldMirror i))
    (hr : JointMirrors M) {δ t A B : ℝ} (hδ : 0 < δ) (ht : |t| < δ)
    {u v : h.gram.Space} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B)
    (he : ∀ s : ℝ, |s| < δ → ⟪u,physical h (cutLine i j δ s) v⟫_ℂ =
      M n a (productTest (probes (moving S (s • axis j) y) m))) :
    |mollify M a m (moving S (t • axis j) y) - mollify M a m y| ≤
      2 * (A*B) / δ * |t| := by
  have h0 := he 0 (by simpa using hδ)
  simp only [Complex.ofReal_zero,zero_smul,moving_zero] at h0
  have hb := cutLine_norm h hr j ht u v
  rw [he t ht,h0] at hb
  unfold mollify
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hb.trans ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
      (by norm_num)) hδ.le) (abs_nonneg _)

theorem JointMirrors.localCut (hr : JointMirrors M) (hm : RepresentsMoments μ M)
    (hb : JointSeparatedBound μ) : LocalCut M := by
  intro n a x i j hx S b hL hR
  obtain ⟨k,l,e,heL,heR⟩ := split_indices S
  let h := hr.axis i
  let w := (-b) • Rotation.axis i
  let L (p : Fin k) := (coordinateFieldMirror i).reflect (x (e (Fin.castAdd l p)) + w)
  let R (q : Fin l) := x (e (Fin.natAdd k q)) + w
  have hw : w i = -b := by simp [w,Rotation.axis]
  have hLp (p : Fin k) : 0 < L p i := by
    simp only [L,coordinateFieldMirror_reflect_apply,ite_true,Pi.add_apply,hw]
    linarith only [hL _ (heL p)]
  have hRp (q : Fin l) : 0 < R q i := by
    simp only [R,Pi.add_apply,hw]
    linarith only [hR _ (heR q)]
  have ht : Function.Injective (fun z : Point 2 => z + w) := fun _ _ he => add_right_cancel he
  have hLi : Function.Injective L :=
    (coordinateFieldMirror i).reflect.injective.comp
      (ht.comp (hx.comp (e.injective.comp (Fin.castAdd_injective k l))))
  have hRi : Function.Injective R :=
    ht.comp (hx.comp (e.injective.comp (Fin.natAdd_injective l k)))
  obtain ⟨r,hr',A,hA,hpr,HA⟩ := smearing_bound h hm hb L hLi hLp
  obtain ⟨s,hs,B,hB,hps,HB⟩ := smearing_bound h hm hb R hRi hRp
  let δ := min r s / 3
  have hδ : 0 < δ := by unfold δ; positivity
  have hv : ‖δ • Rotation.axis i‖ = δ := by rw [norm_smul,norm_axis,mul_one,Real.norm_of_nonneg hδ.le]
  have hrδ : 3*δ ≤ r := by unfold δ; linarith [min_le_left r s]
  have hsδ : 3*δ ≤ s := by unfold δ; linarith [min_le_right r s]
  refine ⟨δ,hδ,2 * (A*B) / δ,by positivity,?_⟩
  filter_upwards [radius_tendsto.eventually_le_const hδ] with m hm'
  intro y hy t ht
  have hf (p) : IsUnitBumpAt (leftBlock i e y m (w + δ • Rotation.axis i) p) (L p) r := by
    apply recenter ((isUnitBumpAt_unitBumpTest _ _ _).reflect_of_isometry
      (coordinateFieldMirror_reflect_isometry i))
    unfold L
    rw [(coordinateFieldMirror_reflect_isometry i).dist_eq]
    exact (block_dist hy hm' w _ hv _).trans hrδ
  have hg (q) : IsUnitBumpAt (rightBlock e y m (w - δ • Rotation.axis i) q) (R q) s := by
    apply recenter (isUnitBumpAt_unitBumpTest _ _ _)
    exact (block_dist hy hm' w _ ((norm_neg _).trans hv) _).trans hsδ
  exact cut_difference a m y S i j h hr hδ ht (HA _ _ hf) (HB _ _ hg)
    (cut_matrix hm hr h a y m S e heL heR w δ j
      (positive_support hr'.le hpr hf) (positive_support hs.le hps hg))

theorem Represents.exists_chart (hd : Represents M K) (hm : RepresentsMoments μ M)
    (hr : JointMirrors M) (hb : JointSeparatedBound μ) : ∃ H, ChartDensity M H :=
  hd.chart_of_local hm (hr.localCut hm hb).localMollifier

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
