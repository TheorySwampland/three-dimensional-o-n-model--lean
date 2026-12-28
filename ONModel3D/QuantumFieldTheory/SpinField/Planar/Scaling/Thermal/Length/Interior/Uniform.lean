module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Path

/-! For a prescribed ratio one can stay inside the original mass
window. Work at a finer integer radius and use a direct bond path
whenever that radius would round to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)

variable {β c D : ℝ} {s t B M : ℕ}

private theorem finer (hM : 9 ≤ M) (hs : M ≤ s) (ht : t ≤ B*s) :
    ∃ r : ℕ, 1 ≤ r ∧ M*r ≤ s ∧ t ≤ B*(2*M)*r := by
  let r := s / M
  have hr : 1 ≤ r := Nat.div_pos hs (by omega)
  have hmr : M*r ≤ s := Nat.mul_div_le _ _
  have h₀ : M ≤ M*r := Nat.le_mul_of_pos_right _ hr
  have h₁ : s % M < M := Nat.mod_lt _ (by omega)
  have h₂ : s % M + M*r = s := Nat.mod_add_div _ _
  refine ⟨r,hr,hmr,ht.trans ?_⟩
  rw [Nat.mul_assoc B,Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Arbitrary integer radii and arbitrary remaining exterior radii.
No density comparison at a scale greater than `s` is needed. -/
theorem Density.clear (hd : Density D c) (hc : 0 < c) (B : ℕ) :
    ∃ d > (0 : ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s t : ℕ,
      1 ≤ s → s ≤ t → t ≤ B*s → (s : ℝ) * m β ≤ D → ∀ N z (q : ↥(box N) → ℝ),
      Linear.Clear q z (11*t) → ∀ x ∈ box (3*t), ∀ y ∈ box (3*t),
        d * axial (XY.freeState β) s ≤
          response (freeGraph (in_band hb).1.le (box N)) q (place N z x) (place N z y) := by
  obtain ⟨B₀,_,hdrop⟩ := Interior.enlargement
  let M := max B₀ 9
  have hM : 9 ≤ M := le_max_right ..
  have hK : 0 < 9^3/c := by positivity
  obtain ⟨a,ha,hpath⟩ := Interior.path (18*(B*M))
  refine ⟨min a (Interior.fraction (9^3/c) (6*(B*(2*M)))),lt_min ha
    (Interior.fraction_pos hK _),fun β hb s t _ hst ht hm N z q hq x hx y hy => ?_⟩
  have hβ := in_band hb
  have hr := free_regular hβ
  rcases lt_or_ge s M with hs|hs
  · have hg : axial (XY.freeState β) s ≤ 1 :=
      (hr.axial_antitone (Nat.zero_le _)).trans_eq (free_axial_zero β)
    refine (mul_le_mul (min_le_left ..) hg (hr.axial_nonneg _) ha.le).trans ?_
    rw [mul_one]
    refine hpath β hb hq _ (Cut.box_subset (by omega) hx) _ (Cut.box_subset (by omega) hy) ?_
    have := ht.trans (Nat.mul_le_mul_left B hs.le)
    exact (NonGaussian.Charge.Cube.l1_le (sub_mem_double_box hy hx)).trans (by omega)
  obtain ⟨r,hr',hMr,htr⟩ := finer hM hs ht
  have h9 := (Nat.mul_le_mul_right r hM).trans hMr
  have hp := hd β hb (9*r) (by omega) (window_mono hβ h9 hm)
  have hrow := (Interior.normalize hβ hr' hc hp).1
  have hsmall := (mul_le_mul_of_nonneg_left (hr.axial_antitone (hMr.trans hst))
    (by norm_num : (0 : ℝ) ≤ 24)).trans (hdrop M (le_max_left ..) β hβ r hr')
  refine le_trans ?_ (Interior.long hβ hq (by omega) hsmall hK hrow htr hx hy)
  exact mul_le_mul (min_le_right ..) (hr.axial_antitone h9) (hr.axial_nonneg _)
    (Interior.fraction_pos hK _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
