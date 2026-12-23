module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction

/-! Separated words of the free state with one short auxiliary dipole. The short leg is exchanged at the word itself, so its distance enters only through the two point function and through the three point reading at one mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Threshold Relative Relative.Weak NearLeg
open Bridge.Arm (labels legSum)
open Charge.Tail (radius radius_sub)
open Critical (slidingConstant slidingConstant_pos)
open Dipole (corr)
open Dipole.Label (Far)
open Encounter
open Qualification (amplitude amplitude_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

/-- The correlations of the free state in the form of a residual state. -/
def lattice (hν : IsFreeBoundaryState betaChi ν) : State where
  read := corr ν
  one := Dipole.corr_one ν
  nonneg := Dipole.corr_nonneg hν
  inv := Dipole.corr_inv ν
  ginibre := Dipole.corr_ginibre hν
  leg := Dipole.corr_leg hν

theorem lattice_pair (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    (lattice hν).pair x y = twoPoint ν (x-y) := Dipole.corr_dipole hν x y

theorem lattice_visit (hν : IsFreeBoundaryState betaChi ν) (x u v : Site) :
    (lattice hν).visit x u v = Bridge.fourPoint ν x x u v := by
  simp only [State.visit,lattice,sq]
  rfl

theorem lattice_interior (hν : IsFreeBoundaryState betaChi ν) (A : Finset Site) :
    Interior ν (lattice hν) A where
  lower x _ y _ := by
    rw [lattice_pair]
    linarith only [twoPoint_nonneg hν (x-y)]
  pair x _ y _ := (lattice_pair hν x y).le
  visit x _ u _ v _ := (lattice_visit hν x u v).le
  source _ _ _ _ _ _ _ := le_rfl

/-- The box density at a larger radius is at most a fixed multiple. -/
theorem density_far (hν : IsFreeBoundaryState betaChi ν) {r R : ℕ} (hr : 0 < r) (h : r ≤ R) :
    boxDensity ν R ≤ slidingConstant * boxDensity ν r := by
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (hr.trans_le h)
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hs := slidingConstant_pos
  have hb := boxSum_pos hν r
  have hrR : (r:ℝ) ≤ R := Nat.cast_le.mpr h
  have hh := boxSum_scale hν hr h
  have hu : boxSum ν R / (R:ℝ)^3 = boxSum ν R / (R:ℝ)^2 / R := by field_simp
  have hv : slidingConstant * (boxSum ν r / (r:ℝ)^3) = slidingConstant * (boxSum ν r / (r:ℝ)^2) / r := by
    field_simp
  rw [boxDensity,boxDensity,hu,hv]
  exact div_le_div₀ (by positivity) hh hr' hrR

/-- A separated word whose near leg has a short distance to one of its marks. The two terms are the
short leg at a far mark and the reading at the near mark. The spacing is that of a given bound for
separated words. -/
theorem auxiliary_full (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) {m D : ℕ}
    {C : ℝ} (hC : 1 ≤ C) (hd : ∀ r : ℕ, 0 < r → axial ν (D*r) ≤ small m * axial ν r)
    (hg : Full ν m D C) : ∃ C' : ℝ, 0 < C' ∧ ∀ (r i : ℕ) (X Y : List Site) (z t e : Site),
      Spaced (X++Y) t (D*r) r → X.length + Y.length = m → X.length = Y.length + 1 →
      z ∈ X → (2:ℝ)^i ≤ ‖e‖ → ‖e‖ ≤ 2*(2:ℝ)^i → 4*2^i ≤ r →
        corr ν (Weak.source X Y (z+e) t) ≤
          C' * (72 * amplitude ν (r/4))^(m-1) *
            (72 * amplitude ν (r/4) * axial ν (2^i) + width ν ρ i * boxDensity ν r) := by
  obtain ⟨Z,hZ,hc⟩ := control hν hρ hρ'
  have hs := slidingConstant_pos
  let K := Z * slidingConstant
  have hK : 0 < K := mul_pos (zero_lt_one.trans_le hZ) hs
  have ho : 0 ≤ overhead m := by unfold overhead; positivity
  refine ⟨(overhead m + 1) * C * (1+K),by positivity,?_⟩
  intro r i X Y z t e s hm hb hz he he' hr
  have hr₀ := s.pos
  have hri : 2^i ≤ r := le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hr
  have hr' : 4*(2:ℝ)^i ≤ r := by exact_mod_cast hr
  have hp (y) (hy : y ∈ X) := List.mem_append_left Y hy
  have hA := amplitude_pos hν (r/4)
  have hw := width_pos hν ρ i
  have hb₀ := boxDensity_pos hν hr₀
  have hax := Threshold.axial_pos hν (2^i)
  set V := 72 * amplitude ν (r/4) with hV
  have hV₀ : 0 < V := by positivity
  let H := axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) / V
  have hH : V * H = V * axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) := by
    unfold H
    field_simp
  have hnear : dist (z+e) z = ‖e‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hpow : 0 < (2:ℝ)^i := by positivity
  -- the short leg is far from every other mark
  have hfar {y : Site} (hy : y ∈ X) (hne : y ≠ z) : Far r (z+e) y := by
    have h₁ := s.apart (hp _ hy) (hp _ hz) hne
    have h₂ := dist_triangle y (z+e) z
    have h₃ : (r:ℝ) ≤ D*r := by exact_mod_cast s.le
    unfold Far at *
    push_cast at h₁
    rw [dist_comm (z+e) y]
    linarith only [h₁,h₂,h₃,hnear,he',hr',hpow]
  let f := Mirror.tip r 0
  have hf (y : Site) : Offset r y (f y) := .inl rfl
  let A := (X++Y++[t]++X.map f).toFinset
  have hmem {y : Site} (hy : y ∈ X++Y++[t]++X.map f) : y ∈ A := List.mem_toFinset.mpr hy
  have key := (lattice_interior hν A).weak (w := z+e) (a := 1) (V := V) (H := H) (f := f) hν s hm hb
    (fun y hy => hmem (List.mem_append_left _ (List.mem_append_left _ hy)))
    (hmem (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self t))))
    (fun y hy => hmem (List.mem_append_right _ (List.mem_map_of_mem hy))) (fun y _ => hf y)
    (hd r hr₀) hg hC zero_le_one le_rfl (by positivity) ?_ ?_
  · rw [one_mul] at key
    refine key.trans ?_
    have hm₀ : 0 < m := by omega
    have hv : V^m = V^(m-1)*V := by rw [← pow_succ,Nat.sub_add_cancel hm₀]
    rw [hv,show overhead m * C * (V^(m-1)*V) * H = overhead m * C * V^(m-1) * (V*H) by ring,hH]
    have h₁ : V * axial ν (2^i) + K * (width ν ρ i * boxDensity ν r) ≤
        (1+K) * (V * axial ν (2^i) + width ν ρ i * boxDensity ν r) := by
      linarith only [mul_nonneg hK.le (mul_pos hV₀ hax).le,mul_pos hw hb₀]
    calc _ ≤ (overhead m + 1) * C * V^(m-1) *
          ((1+K) * (V * axial ν (2^i) + width ν ρ i * boxDensity ν r)) := by gcongr; linarith only
      _ = _ := by ring
  · intro y hy
    rw [one_mul,lattice_pair]
    refine (Mirror.magnetic hν (r := 2^i) ?_).trans (le_add_of_nonneg_right (by positivity))
    by_cases hne : y = z
    · rw [hne,Far,dist_comm,hnear]
      exact_mod_cast he
    · exact (hfar hy hne).symm.mono hri
  · intro x hx y hy
    rw [one_mul,lattice_visit,hH]
    have hyx := s.inward (hp _ hy) (hp _ hx) (hf y)
    by_cases hne : x = z
    · subst x
      rw [Mirror.center hν,add_sub_cancel_left]
      have hl : (r:ℝ) ≤ ‖f y - z‖ := by rw [← dist_eq_norm]; exact hyx
      have h₁ := hc i e (f y - z) he (by linarith only [hl,hr',hpow])
      have h₂ : boxDensity ν (radius (f y - z)) ≤ slidingConstant * boxDensity ν r :=
        density_far hν hr₀ (by exact_mod_cast (cast_radius (f y - z)).symm ▸ hl)
      refine h₁.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      calc _ ≤ Z * (slidingConstant * boxDensity ν r) * width ν ρ i := by gcongr
        _ = _ := by unfold K; ring
    · refine (Mirror.local_upper hν (hfar hx hne) hyx).trans (le_trans ?_
        (le_add_of_nonneg_right (by positivity)))
      exact mul_le_mul (by linarith only [hA,hV]) (Threshold.axial_antitone hν hri)
        (Threshold.axial_nonneg hν _) hV₀.le

theorem auxiliary_short (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ (r i : ℕ) (X Y : List Site) (z t e : Site),
      Spaced (X++Y) t (D*r) r → X.length + Y.length = m → X.length = Y.length + 1 →
      z ∈ X → (2:ℝ)^i ≤ ‖e‖ → ‖e‖ ≤ 2*(2:ℝ)^i → 4*2^i ≤ r →
        corr ν (Weak.source X Y (z+e) t) ≤
          C * (72 * amplitude ν (r/4))^(m-1) *
            (72 * amplitude ν (r/4) * axial ν (2^i) + width ν ρ i * boxDensity ν r) := by
  obtain ⟨D,C,hD,hC,hd,hg⟩ := Weak.full hν m
  obtain ⟨C',hC',h⟩ := auxiliary_full hν hρ hρ' hC hd hg
  exact ⟨D,C',hD,hC',h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
