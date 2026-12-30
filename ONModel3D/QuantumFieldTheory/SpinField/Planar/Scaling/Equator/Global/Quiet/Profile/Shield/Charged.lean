module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Charge

/-! The wall representatives may be inserted simultaneously on the two
sides of the annuli. All comparisons use the original finite graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed
open Price (Charged mean)

variable {Ω : Finset Site} {a : Site → ℝ} {R n : ℕ} {k U V : ℝ} {F G : Observable}

theorem Stack.charged (h : Stack Ω a k R (n+1)) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k)
    (hf : Charged Ω (Ω ∩ box (8*R)) (Ω ∩ box R) a F U)
    (hg : Charged Ω (Ω \ box (8*radius R (n+1))) (Ω \ box (512*radius R (n+1)-1)) a G V) :
    |cov Ω a F G| ≤ attenuation k n * U * V := by
  let T := 512*radius R (n+1)-1
  have ht : R ≤ T := by
    have := radius_ge R (n+1)
    unfold T
    omega
  have hl : Ω \ box T ⊆ Ω \ (Ω ∩ box R) := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx,fun h => hn (Critical.Cut.box_subset ht (Finset.mem_inter.mp h).2)⟩
  have hr : Ω ∩ box R ⊆ Ω \ (Ω \ box T) := by
    intro x hx
    obtain ⟨hx,hm⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx,fun h => (Finset.mem_sdiff.mp h).2 (Critical.Cut.box_subset ht hm)⟩
  obtain ⟨P,hP,hp,hp₀,hp₁⟩ := hf.representative
  obtain ⟨Q,hQ,hq,hq₀,hq₁⟩ := hg.representative
  have hu : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  have hm : mean Ω a F = mean Ω a P := by simpa only [mul_one] using hp₁ 1 hu (fun _ _ _ => rfl)
  have hn : mean Ω a G = mean Ω a Q := by simpa only [mul_one] using hq₁ 1 hu (fun _ _ _ => rfl)
  have he : cov Ω a F G = cov Ω a P Q := by
    rw [cov,cov,hp₁ G hg.bounded (hg.support.mono (Finset.coe_subset.mpr hl)),hm,hn,
      mul_comm P G,hq₁ P hP (hp.mono (Finset.coe_subset.mpr hr)),mul_comm Q P]
  rw [he]
  exact (h.borel o hR ha hk hP hp hQ hq).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hp₀ (attenuation_nonneg _ _)) hq₀
    (abs_nonneg_mean _ _ _) (mul_nonneg (attenuation_nonneg _ _) hf.nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
