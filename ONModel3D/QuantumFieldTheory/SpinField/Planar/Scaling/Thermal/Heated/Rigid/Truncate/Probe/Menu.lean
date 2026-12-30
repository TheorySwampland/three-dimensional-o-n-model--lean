module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Replace

/-! A bounded predictor pays the change of measure before the polynomial approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Detect (Row freeCube gibbsAverage)
open Detect.Displacement.Report (wall support)
open Stress.Fixed.Construction.Displacement.Fold (polynomial scale)
open Stress.Fixed.Construction.Displacement.Report (Expansion.mono Expansion.properties)

variable {β δ d N : ℝ} {K n p r m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}

/-- An approximation measured by every reader of norm at most N on the doubled cube. -/
def Approx (K p : ℕ) (δ : ℝ) (n : ℕ) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : Prop :=
  ∀ (l : Observable → ℝ) (N : ℝ), 0 ≤ N → Reader β (2*(K*r)) l →
    Strong β p l (2*(K*r)) N → ∀ X : Observable, Continuous X →
    DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
    ∃ Y ∈ polynomial ν n (4*r), |l X - l Y| ≤ N*δ

theorem Approx.mono {j : ℕ} (h : Approx K p δ n β ν r) (hn : n ≤ j) : Approx K p δ j β ν r := by
  intro l N hN hl hb X hX hx hu
  obtain ⟨Y,hY,hy⟩ := h l N hN hl hb X hX hx hu
  exact ⟨Y,Expansion.mono hY hn,hy⟩

private theorem bounded_wall (hp : 6 ≤ p) (hr : 0 < r) (hδ : 0 < δ)
    (hX : Continuous X) (hb : ∀ σ, |X σ| ≤ 2)
    (hm : Detect.Displacement.Odd.moment β r X ≤ δ^p / 2^(p-6)) :
    high β p X (2*r) ≤ δ := by
  refine le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hδ.le
    ((high_wall (by omega : 0 < p) (by omega : 0 < 2*r) hX).trans ?_)
  have hi (q : ℕ) := (IsBoundedObservable.of_continuous (hX.abs.pow q)).integrable (freeCube β (2*r))
  have he (σ) : |X σ|^p ≤ 2^(p-6) * |X σ|^6 := by
    have he' := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hb σ) (p-6)) (pow_nonneg (abs_nonneg (X σ)) 6)
    rwa [← pow_add,Nat.sub_add_cancel hp] at he'
  refine (integral_mono (hi p) ((hi 6).const_mul _) he).trans ?_
  rw [integral_const_mul,mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^(p-6))).mp hm

theorem approx_of_menu {J : ℕ} {F : Fin J → Observable}
    (hν : Row β ν) (hK : 17 ≤ K) (hr : 0 < r) (hp : 6 ≤ p) (hδ : 0 < δ)
    (hs : ∀ Z : Observable, Measurable Z → DependsOn Z (box (K*r) : Set Site) →
      (∀ σ, |Z σ| ≤ 2) → (∫ σ, |Z σ|^2 ∂ν.toMeasure) ≤ 2*d →
        Detect.Displacement.Odd.moment β (K*r) Z ≤ (δ/2)^p / 2^(p-6))
    (hF : ∀ j, Continuous (F j) ∧ ∀ σ, |F j σ| ≤ 1)
    (hf : ∀ j, DependsOn (F j) (box (3*(4*r)) : Set Site))
    (hm : Infrared.Panel.Predicts ν F (box (K*r) \ box (16*r)) (box r) d)
    (hY : ∀ j, ∃ Y ∈ polynomial ν n (4*r), high β p (F j - Y) (2*(K*r)) ≤ δ/2) :
    Approx K p δ n β ν r := by
  have hKr : 17*r ≤ K*r := Nat.mul_le_mul_right r hK
  intro l N hN hl hb X hX hx hu
  obtain ⟨j,hj⟩ := hm X ⟨hX.measurable,hu⟩ hx
  obtain ⟨Y,hYm,hy⟩ := hY j
  obtain ⟨hYc,hYs⟩ := Expansion.properties hYm
  obtain ⟨hFc,hFu⟩ := hF j
  have hx' : DependsOn X (box (K*r) : Set Site) := dependsOn_box_mono (by omega) hx
  have hf' : DependsOn (F j) (box (K*r) : Set Site) := dependsOn_box_mono (by omega) (hf j)
  have hq := Detect.Approximation.wall_square hν (by omega) ⟨hX.measurable,hu⟩
    ⟨hFc.measurable,hFu⟩ hx' hf' fun Z hZ hz =>
      hj Z hZ (hz.mono (Finset.coe_subset.mpr
        (Finset.sdiff_subset_sdiff le_rfl (Cut.box_subset (by omega)))))
  have he : ∀ σ, |(X - F j) σ| ≤ 2 := fun σ => by
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by linarith only [hu σ,hFu σ])
  have hd : DependsOn (X - F j) (box (K*r) : Set Site) :=
    fun _ _ e => congrArg₂ (· - ·) (hx' e) (hf' e)
  let W := wall β (K*r) (X - F j)
  have hw : Continuous W := continuous_update _ (hX.sub hFc)
  have hw' := support (β := β) (hX.sub hFc).measurable (by omega : 0 < K*r) hd
  have hw'' := Detect.Displacement.Report.estimate (β := β) (K*r) he
  have hv := bounded_wall hp (by omega) (half_pos hδ) hw hw'' (hs W hw.measurable hw' hw'' hq)
  have h₁ := (hb W hw (dependsOn_box_mono (by omega) hw')).trans (mul_le_mul_of_nonneg_left hv hN)
  change |l (gibbsAverage β (box (K*r-1)) (X-F j))| ≤ N*(δ/2) at h₁
  rw [hl.wall (by omega) (hX.sub hFc),hl.sub hX hFc] at h₁
  have h₂ := (hb _ (hFc.sub hYc) (dependsOn_box_mono (by omega : 3*(4*r) ≤ 2*(K*r))
    (fun _ _ e => congrArg₂ (· - ·) (hf j e) (hYs e)))).trans (mul_le_mul_of_nonneg_left hy hN)
  rw [hl.sub hFc hYc] at h₂
  exact ⟨Y,hYm,(abs_sub_le _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
end
