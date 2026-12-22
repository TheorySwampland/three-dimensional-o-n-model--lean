module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Price

/-! Reflect a charged pair with two arbitrary auxiliary sites on the short mesh, allowing the direction to differ on the two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

theorem initial (hu : Edge r x u) (hv : Edge r y v) (hr : 0 < r)
    (hd : r ≤ d) (hxy : Far (d+2*r) x y) :
    ∃ h : Patch {x,y} d r, Layout h.domain [x] [y] [v] [u] := by
  have hne := far_ne (by omega : 0 < d+2*r) hxy
  have h : Patch {x,y} d r := by
    refine ⟨hr,hd,?_⟩
    intro a ha b hb hab
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · contradiction
    · exact hxy
    · exact hxy.symm
    · contradiction
  have hx : x ∈ h.domain.centers := Set.mem_insert _ _
  have hy : y ∈ h.domain.centers := Set.mem_insert_of_mem _ rfl
  have h₁ : dist x u = r := (dist_comm ..).trans hu.length
  have h₂ := hv.length
  have h₃ : (r:ℝ) < dist x v := by
    unfold Far at hxy
    push_cast at hxy
    linarith only [hxy,h₂,dist_triangle x v y,show 0 < (d:ℝ) by exact_mod_cast hr.trans_le hd]
  have h₄ : (r:ℝ) < dist u y := by
    unfold Far at hxy
    push_cast at hxy
    linarith only [hxy,h₁,dist_triangle x u y,show 0 < (d:ℝ) by exact_mod_cast hr.trans_le hd]
  have hvu : v ≠ u := fun he => h₃.ne ((congrArg (dist x) he).trans h₁).symm
  have hxu : x ≠ u := far_ne hr h₁.ge
  have hyv : y ≠ v := Ne.symm (far_ne hr h₂.ge)
  have hxv : ¬zone r x v := fun hz => h₃.not_ge ((dist_comm ..).trans_le hz.dist_le)
  have hyu : ¬zone r y u := fun hz => h₄.not_ge hz.dist_le
  refine ⟨h,by simp [hne],⟨by simpa using hx,?_,by simp [hxu]⟩,
    ⟨by simpa using hy,?_,by simp [hyv]⟩,?_,?_,by simp [hvu]⟩
  · simpa using! hxv
  · simpa using! hyu
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨y,hy,hv.grid,h₂.le⟩
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨x,hx,hu.grid,hu.length.le⟩

theorem two (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (L : ℕ) (C : ℝ), 3 ≤ L ∧ 1 ≤ C ∧ ∀ {r : ℕ} {x y u v : Site},
      0 < r → Edge r x u → Edge r y v → Far (L*r) x y →
      mixed ν x y v u ≤ C * amplitude ν (r/4)^2 * axial ν r := by
  obtain ⟨K,hK,hk⟩ := uniform 2 2
  obtain ⟨δ,hδ,h₁,hl⟩ := pad_lower hν 2
  obtain ⟨d,hd,hdrop⟩ := Qualification.fixed_axial_drop hν (inv_pos.mpr hδ)
  refine ⟨d+2,K*81,by omega,by linarith,?_⟩
  intro r x y u v hr hu hv hxy
  rw [Nat.add_mul] at hxy
  obtain ⟨h,hf⟩ := initial hu hv hr (Nat.le_mul_of_pos_left r hd) hxy
  have he := h.estimate hν h₁ ((inv_mul_le_iff₀ hδ).mp (hdrop r hr)) hl
  have hb := hk hν he le_rfl _ _ _ _ (by simp) (by simp) hf (by simp)
  rw [Bound,mixed_eq] at hb
  refine hb.trans_eq ?_
  simp only [cost,List.length_cons,List.length_nil,price_cons,price_nil,mul_one]
  rw [← rate_sq hν r]
  norm_num
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
