module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Fine
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth.Room
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Mirror

/-! The lattice report of width ε against the reference report, with the mirror
distance ρ explicit. The bound is a fixed power of 1/ρ times a power of ε. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {W : Grid.Window} {Y : Grid.Marks} {A C γ c H b α κ ρ t : ℝ}

private theorem box_width (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : t * depth A t ≤ ρ / ratio 102 0) {n : ℕ} (hℓ : 8 ≤ (n:ℝ)*t)
    (i j : Fin 3) : InBox ν ⌊ρ*n⌋₊ (fun σ => atWidth (Net.reading W ν Y k) A n t σ i j) := by
  have hd := zero_lt_one.trans_le (ratio_one (by norm_num : (102:ℝ) ≤ 102) 0)
  let g : ℕ → ℝ := fun _ => t
  have hM : 1 ≤ depth A (g n) := depth_one hA ht ht'
  have hl : 4 ≤ length g n := by change 4 ≤ (n:ℝ)*t; linarith only [hℓ]
  have hy := sample_translates hν W Y hk hl hM (le_refl 102)
  have hr : radius g n ≤ reportRadius g 102 A n :=
    radius_le hM ht ht' (by norm_num : (1:ℝ) ≤ 102)
  have hw : reach 0 (support g 102 A n) ≤ ⌊ρ*n⌋₊ := by
    apply Nat.le_floor
    refine (reach_le (le_refl 102) hM hℓ 0).trans ?_
    rw [length,mul_assoc (n:ℝ),mul_left_comm,mul_comm ρ]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hd).mp hs) (Nat.cast_nonneg _)
  have he : 0 < support g 102 A n := Nat.cast_pos.mp
    ((lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hl).trans_le (support_le (le_refl 102) hM hℓ))
  have hl' := (reach_lower 0 (support g 102 A n)).1
  refine (hy.average (radius g n) i j).inBox.enlarge ?_
  have hf : 2 * reportRadius g 102 A n + 1 ≤ ⌊ρ*n⌋₊ := by
    change support g 102 A n + 1 ≤ _
    omega
  omega

private theorem amount_le {B : ℝ} (hB : 0 ≤ B) (hb : (6*rate*B) * (t^4 * depth A t^24) ≤ ρ)
    {n s : ℕ} (hp : 0 < t) (hn : 0 < (n:ℝ)*t) (hs : 0 < s) (hs' : ρ*n ≤ 2*(s:ℝ)) :
    (3*rate*⌊n*t^8⌋₊ / (s:ℝ)) * (B * (n*t)⁻¹ ^ 3 * depth A t ^ 24) ≤ t / (n:ℝ)^3 := by
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left hn hp.le
  have h₀ := Nat.cast_pos (α := ℝ) |>.mpr hs
  have hr := rate_pos
  have hc : 3 * rate * B * (⌊n*t^8⌋₊ : ℝ) * depth A t ^ 24 ≤ s * t^4 := by
    calc
      _ ≤ 3 * rate * B * (n*t^8) * depth A t ^ 24 := by
        gcongr
        exact Nat.floor_le (by positivity)
      _ = (6*rate*B*(t^4*depth A t^24))*n/2*t^4 := by ring
      _ ≤ ρ*n/2*t^4 := by gcongr
      _ ≤ s*t^4 := mul_le_mul_of_nonneg_right (by linarith only [hs']) (by positivity)
  field_simp
  linarith only [hc]

private theorem remove_width (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) {n : ℕ} (ht : 0 < t) (ht' : t ≤ 1) (hM : 1 ≤ depth A t)
    (hs : 102 * (t * depth A t) ≤ ρ/32) (hn : 4 ≤ (n:ℝ)*t) (hn' : 32 ≤ ρ*(n:ℝ))
    (hb : (6*rate*entryPrice W k 2) * (t^4 * depth A t^24) ≤ ρ) (i j : Fin 3) :
    InBox ν ⌊ρ*n⌋₊ (fun σ => Net.reading W ν Y k ((n:ℝ)*t) (depth A t) σ i j) ∧
    Shell.mirror ν (fun σ => (atWidth (Net.reading W ν Y k) A n t -
      Net.reading W ν Y k ((n:ℝ)*t) (depth A t)) σ i j) ⌊ρ*n⌋₊ ≤ t/(n:ℝ)^3 := by
  obtain ⟨hs₀,hr,hl,_,_,hw⟩ := Pair.Smooth.rounded ht hn' hs hM ht'
  let X : Observable := fun σ => Net.reading W ν Y k ((n:ℝ)*t) (depth A t) σ i j
  let s := ⌊ρ*(n:ℝ)⌋₊
  let l := ⌊n*t^8⌋₊
  have hx := Pair.Smooth.controlled hν W Y hk hn hM i j
  refine ⟨hx.inBox.enlarge (by omega),?_⟩
  have hf : Shell.mirror ν X (s/2) ≤ entryPrice W k 2 * ((n:ℝ)*t)⁻¹ ^ 3 * depth A t ^ 24 := by
    refine (Displacement.Odd.mirror_second hν hx.bounded _).trans ?_
    simp only [sq_abs]
    exact Real.sqrt_le_iff.mpr ⟨hx.nonneg,hx.moment ν (Or.inl rfl)⟩
  have hw' := Displacement.average_error hν hx.inBox hr hl hs₀
    (S := box l) (f := id) ⟨0,Displacement.origin_mem l⟩ (fun _ hu => hu)
  change Shell.mirror ν (average (box l) id X - X) s ≤ _
  rw [← neg_sub]
  simp only [Shell.mirror,Pi.neg_apply,neg_mul_neg]
  refine hw'.trans ((mul_le_mul_of_nonneg_left hf ?_).trans
    (amount_le (entryPrice_pos W hk 2).le hb ht (by linarith only [hn]) hs₀ hw))
  have := rate_pos
  positivity

/-- The bound with an explicit power of the mirror distance. -/
theorem lattice_explicit (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H b) :
    ∃ η d B : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < d ∧ 0 < B ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ε^η ≤ d*ρ → (1 ≤ depth A ε ∧ 102 * (ε * depth A ε) ≤ ρ/32) ∧ ∀ᶠ n : ℕ in atTop, ∀ i j,
      let U := Net.reading W ν Y k
      let X := fun σ => (reading U (reportScale α κ) A n - U ((n:ℝ)*ε) (depth A ε)) σ i j
      InBox ν ⌊ρ*n⌋₊ X ∧ (n:ℝ)^3 * Shell.mirror ν X ⌊ρ*n⌋₊ ≤ B * ρ⁻¹^30 * ε^η := by
  obtain ⟨δ,G,τ,hδ,hG,hτ,he⟩ := compare_explicit (W := W) (Y := Y) hν hk hA hp hU hr
  obtain ⟨J,hJ,hb⟩ := Shell.mirror_bound_of_twist hν Current.bounded_twist
  have hq := zero_lt_one.trans_le (ratio_one (by norm_num : (102:ℝ) ≤ 102) 0)
  have hrate := rate_pos
  have hE := entryPrice_pos W hk 2
  let R := 3264 + 16 * ratio 102 0
  obtain ⟨η,d,hη,hη₁,hηδ,hd,hfine⟩ := exists_fine (A := A) (C := 6*rate*entryPrice W k 2) (R := R)
    (by positivity) (by positivity) hτ hδ
  refine ⟨η,d,J*32^3*(G*64^27)+1,hη,hη₁,hd,by positivity,fun ρ hρ hu ε hε hs => ?_⟩
  have hf := hfine ρ hρ hu ε hε hs
  have hM : 1 ≤ depth A ε := depth_one hA hε hf.one
  have hs₁ : 102 * (ε * depth A ε) ≤ ρ/32 := by
    have h₁ := hf.width.trans (div_le_div_of_nonneg_left hρ.le (by norm_num : (0:ℝ) < 3264)
      (le_add_of_nonneg_right (by positivity) : (3264:ℝ) ≤ R))
    linarith only [h₁]
  have hs₂ : ε * depth A ε ≤ ρ/16 / ratio 102 0 := by
    rw [div_div]
    exact hf.width.trans (div_le_div_of_nonneg_left hρ.le (by positivity)
      (le_add_of_nonneg_left (by norm_num)))
  have hρ' : 0 < ρ/16 := by positivity
  have hg := tendsto_nhdsWithin_iff.mpr
    ⟨(reportScale_bound hp.alpha hp.kappa).tendsto_zero,
      (Eventually.of_forall fun n => reportScale_pos α κ n : ∀ᶠ n in atTop,
        reportScale α κ n ∈ Set.Ioi (0:ℝ))⟩
  refine ⟨⟨hM,hs₁⟩,?_⟩
  filter_upwards [he (ρ/16) hρ' (by linarith only [hu]) ε hε hf.one hf.room hf.power,
    Pair.Width.interior hρ,hg.eventually (entry_width (W := W) (Y := Y) hν hk hA hρ'),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hε).eventually_ge_atTop 8,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hρ).eventually_ge_atTop 32,
    hp.length.eventually_ge_atTop 8,eventually_gt_atTop 0] with n hn hl hd h₅ h₃₂ h₆ h₇
  intro i j U X
  obtain ⟨hR,hs'⟩ := remove_width (W := W) (Y := Y) hν hk hε hf.one hM hs₁ (by linarith only [h₅]) h₃₂ hf.amount i j
  have hGb := box_width (W := W) (Y := Y) hν hk hA hε hf.one hs₂ h₅ i j
  let F := reading U (reportScale α κ) A n
  let V := atWidth U A n ε
  let R' := U ((n:ℝ)*ε) (depth A ε)
  have hF : InBox ν ⌊ρ/16*n⌋₊ (fun σ => F σ i j) := by
    unfold F
    rw [reading_width]
    exact hd n h₆ i j
  have hZ : InBox ν ⌊ρ/16*n⌋₊ (fun σ => (F - V) σ i j) := box_sub hF hGb
  have hle : ⌊ρ/16*n⌋₊ ≤ ⌊ρ*n⌋₊ := by have := hl.2.1; omega
  have hV : InBox ν ⌊ρ*n⌋₊ (fun σ => (V - R') σ i j) := box_sub (hGb.enlarge hle) hR
  refine ⟨box_sub (hF.enlarge hle) hR,?_⟩
  rw [show X = _ from split F V R' i j]
  refine (mul_le_mul_of_nonneg_left (Displacement.add_le hν (hZ.enlarge hle) hV) (by positivity)).trans ?_
  have hi : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hu
  have h₈ : (n:ℝ)^3 * Shell.mirror ν (fun σ => (F - V) σ i j) ⌊ρ*n⌋₊ ≤
      J*32^3*(G*64^27) * ρ⁻¹^30 * ε^η := by
    refine (price hJ hb hρ hl.1 hl.2.1 hl.2.2 rfl hZ).trans ?_
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hf.one hηδ) (by positivity)) (by positivity)).trans_eq ?_
    rw [show (4:ℝ)/(ρ/16) = 64*ρ⁻¹ by field_simp; norm_num,div_eq_mul_inv]
    ring
  have h₉ : (n:ℝ)^3 * Shell.mirror ν (fun σ => (V - R') σ i j) ⌊ρ*n⌋₊ ≤ ρ⁻¹^30 * ε^η := by
    refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans ?_
    have h₁ : (n:ℝ)^3 * (ε/(n:ℝ)^3) = ε := by field_simp
    rw [h₁]
    have h₂ : ε ≤ ε^η := by
      have := Real.rpow_le_rpow_of_exponent_ge hε hf.one hη₁
      rwa [Real.rpow_one] at this
    exact h₂.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hi))
  rw [mul_add]
  refine (add_le_add h₈ h₉).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
