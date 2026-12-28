module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Residence.Bridge

/-! A uniform third moment for the two marked windows in one row.
The sink stays at its chosen lattice site while the free volume grows.
The first moment on the full shell then controls the positive part
of the second moment on every pair of subwindows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Residence

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (freeState freeLaw evaluation)
open NonGaussian Bridge Bridge.Arm Dipole
open Occupation (SeparatedCharge)
open ResidencePower (near far shell extent Cubic Time)
open Qualification (amplitude)
open scoped Topology

variable {ρ K : ℝ}

theorem cubic (hρ : 0 ≤ ρ) (_hr : ρ < 3) (hK : 0 < K)
    (D m : ℕ) (hm : Odd m) (h₃ : 3 ≤ m) (hg : 3 < (3-ρ)*(m:ℝ)) :
    ∃ M > (0:ℝ), ∀ (β : Band) (i : ℕ) (b : Site),
      let ν := freeState (β:ℝ)
      let r := (2:ℕ)^i
      let S := shell D r
      let W := amplitude ν r
      (∀ l : ℕ, 1 ≤ l → l ≤ extent D * r → SeparatedCharge ν 0 b S m l
        (K * (((↑(extent D * r : ℕ):ℝ)^ρ)*W)^m * ((l:ℝ)^(-ρ))^m * twoPoint ν b)) →
      Charge.Regular (amplitude ν) (-ρ) ((2:ℝ)^ρ) r →
      ∀ᶠ n : ℕ in atTop, Cubic (freeLaw β (box n)) b (near r) (far D r) S
        (M * (((r:ℝ)^3)*W)^3) := by
  obtain ⟨L,P,s⟩ := NearLeg.exists_scale hg
  let c := Critical.Drop.axial (freeState (betaChi / 2)) 1 ^ 2 / ((2:ℝ)^ρ)
  have hc : 0 < c := div_pos
    (sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)) (by positivity)
  let Z := max K (1 / c^m)
  have hz : 0 < Z := hK.trans_le (le_max_left ..)
  have he : 1 ≤ extent D := by unfold extent; omega
  have hP := s.pos
  refine ⟨(1 + P * (L:ℝ)^((3-ρ)*m)) * ((2*Z)^(1/(m:ℝ)) * (extent D:ℝ)^3)^3,
    by have : 0 < extent D := he; positivity,?_⟩
  intro β i b ν r S W hs hreg
  have hb := (in_band β.property).1
  have hW : 0 < W := Ratio.amplitude_pos hb _
  let V := ((↑(extent D * r:ℕ):ℝ)^ρ)*W
  have hv : c ≤ V := by
    unfold c
    rw [div_le_iff₀' (by positivity : (0:ℝ) < 2^ρ)]
    have h : amplitude ν 1 ≤ (2:ℝ)^ρ * (((2:ℝ)^i)^ρ * W) :=
      (NearLeg.budget_floor ν ρ i).trans (NearLeg.budget_regular hreg)
    refine ((Ratio.floor β.property (le_refl 1)).trans h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hW.le
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.le_mul_of_pos_left (2^i) he)) hρ
  have hone : 1 ≤ Z * V^m :=
    ((div_le_iff₀ (pow_pos hc m)).mp (show 1 / c^m ≤ Z from le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hv _) hz.le)
  have hp : 0 < twoPoint ν b := spinTwoPoint_pos hb _
  have hv' := hc.trans_le hv
  have hmarks := eventually_marked (ρ := ρ) (D := extent D * r) (E := near r) (F := far D r)
    hb Finset.subset_union_left Finset.subset_union_right hm hone b (by
      intro l hl hL X Y hu hw he' hf
      exact (hs l hl hL X Y hu hw he' hf).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hv'.le m)) (by positivity))
          hp.le))
  filter_upwards [hmarks] with n hn
  rw [← mul_assoc 2] at hn
  exact hn.cubic s h₃ (by unfold r; positivity) hW (by positivity)

private theorem finite_square {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Site}
    {E F S E' F' : Finset Site} {M : ℝ} (hM : 0 < M)
    (h : Cubic ν b E F S M) (he : E' ⊆ E) (hf : F' ⊆ F)
    (hE : E ⊆ S) (hF : F ⊆ S) :
    (∑ x ∈ E', ∑ y ∈ F', max 0 (ResidencePower.second ν b x y))^2 ≤
      4 * M * ∑ x ∈ S, ResidencePower.first ν b x := by
  obtain ⟨Ω,W,w,hw,hc⟩ := h
  let T := ∑ x ∈ S, w x
  have ht : 0 ≤ T := Finset.sum_nonneg hw.nonneg
  have hu : W T ≤ ∑ x ∈ S, ResidencePower.first ν b x := by
    rw [show T = ∑ x ∈ S, w x from rfl,map_sum]
    exact Finset.sum_le_sum hw.one
  have hs (x : Site) (hx : x ∈ E') (y : Site) (hy : y ∈ F') :
      max 0 (ResidencePower.second ν b x y) ≤ 2 * W (w x * w y) := by
    have hz : 0 ≤ W (w x * w y) :=
      (map_zero W).symm.le.trans (hw.mono
        (mul_nonneg (hw.nonneg x (hE (he hx))) (hw.nonneg y (hF (hf hy)))))
    exact max_le (mul_nonneg zero_le_two hz)
      (by linarith only [hw.two x (he hx) y (hf hy)])
  have hsum : (∑ x ∈ E', ∑ y ∈ F', max 0 (ResidencePower.second ν b x y)) ≤
      2 * W (T^2) := by
    have hl := Finset.sum_le_sum (s := E') fun x hx => Finset.sum_le_sum (s := F') (hs x hx)
    simp only [← Finset.mul_sum,← map_sum,← Finset.sum_mul] at hl
    refine hl.trans (mul_le_mul_of_nonneg_left (hw.mono ?_) zero_le_two)
    rw [sq]
    exact mul_le_mul
      (Finset.sum_le_sum_of_subset_of_nonneg (he.trans hE) (fun x hx _ => hw.nonneg x hx))
      (Finset.sum_le_sum_of_subset_of_nonneg (hf.trans hF) (fun x hx _ => hw.nonneg x hx))
      (Finset.sum_nonneg fun y hy => hw.nonneg y (hF (hf hy))) ht
  have hsq := (ResidencePower.square_le hw.mono ht hM hc).trans
    (mul_le_mul_of_nonneg_left hu hM.le)
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => le_max_left ..) hsum 2).trans ?_
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num,mul_assoc 4]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

private theorem limit_square {β : ℝ} (hβ : 0 < β) (b : Site)
    {E F S E' F' : Finset Site} {M : ℝ} (hM : 0 < M)
    (h : ∀ᶠ n : ℕ in atTop, Cubic (freeLaw β (box n)) b E F S M)
    (he : E' ⊆ E) (hf : F' ⊆ F) (hE : E ⊆ S) (hF : F ⊆ S) :
    (∑ x ∈ E', ∑ y ∈ F', max 0 (ResidencePower.second (freeState β) b x y))^2 ≤
      4 * M * ∑ x ∈ S, ResidencePower.first (freeState β) b x := by
  let ν := freeState β
  let σ := fun n => freeLaw β (box n)
  have hl : Tendsto σ atTop (𝓝 ν) := XY.tendsto_freeLaw hβ.le eventually_subset_box
  have hz := ((continuous_spinTwoPoint 2 b).tendsto _).comp hl
  have hp := (spinTwoPoint_pos hβ b).ne'
  have h₁ (x) : Tendsto (fun n => ResidencePower.first (σ n) b x) atTop
      (𝓝 (ResidencePower.first ν b x)) :=
    ((((continuous_visitMoment x b).tendsto _).comp hl).div hz hp).div_const 2
  have h₂ (x y) : Tendsto (fun n => ResidencePower.second (σ n) b x y) atTop
      (𝓝 (ResidencePower.second ν b x y)) := by
    have hc : Continuous fun μ => mixed μ y x 0 b := by
      refine (continuous_readCharge (evaluation y ^ 2 / evaluation x ^ 2 *
        (evaluation (0 : Site) / evaluation b))).congr fun μ => ?_
      simp only [readCharge,mixed,sq]
      rfl
    exact ((((hc.tendsto _).comp hl).div hz hp).div_const 4).sub
      ((((continuous_fourPoint y y x x).tendsto _).comp hl).div_const 2)
  refine le_of_tendsto_of_tendsto
    ((tendsto_finsetSum E' fun x _ => tendsto_finsetSum F' fun y _ =>
      (tendsto_const_nhds (x := (0:ℝ))).max (h₂ x y)).pow 2)
    ((tendsto_finsetSum S fun x _ => h₁ x).const_mul (4*M)) ?_
  exact h.mono fun _ hn => finite_square hM hn he hf hE hF

theorem second (hρ : 0 ≤ ρ) (hr : ρ < 3) (hK : 0 < K)
    (D m : ℕ) (hm : Odd m) (h₃ : 3 ≤ m) (hg : 3 < (3-ρ)*(m:ℝ)) :
    ∃ M > (0:ℝ), ∀ (β : Band) (i : ℕ) (b : Site),
      let ν := freeState (β:ℝ)
      let r := (2:ℕ)^i
      let S := shell D r
      let W := amplitude ν r
      (∀ l : ℕ, 1 ≤ l → l ≤ extent D * r → SeparatedCharge ν 0 b S m l
        (K * (((↑(extent D * r : ℕ):ℝ)^ρ)*W)^m * ((l:ℝ)^(-ρ))^m * twoPoint ν b)) →
      Charge.Regular (amplitude ν) (-ρ) ((2:ℝ)^ρ) r →
      ∀ E F : Finset Site, E ⊆ near r → F ⊆ far D r →
        (∑ x ∈ E, ∑ y ∈ F, max 0 (ResidencePower.second ν b x y))^2 ≤
          M * (((r:ℝ)^3)*W)^3 * ∑ x ∈ S, ResidencePower.first ν b x := by
  obtain ⟨M,hM,h⟩ := cubic hρ hr hK D m hm h₃ hg
  refine ⟨4*M,by positivity,?_⟩
  intro β i b ν r S W hs hreg E F he hf
  have hb := (in_band β.property).1
  have hW : 0 < W := Ratio.amplitude_pos hb _
  have hr' : 0 < r := by unfold r; positivity
  rw [mul_assoc 4 M]
  exact limit_square hb b (by positivity) (h β i b hs hreg) he hf
    Finset.subset_union_left Finset.subset_union_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Residence
