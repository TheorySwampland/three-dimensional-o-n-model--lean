module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite-plane approximants act with the same operator norm in the
actual free-boundary boxes, up to any prescribed error in the vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Matrix Finset Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open UniqueCFT.Entropy renaming weight → bitMass
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit block block_mono block_sdiff data layer sample mem_block)
open Scaling.Equator.Plane.Bridge (Config Row hit row_weight)
open NonGaussian (betaChi)
open scoped Matrix.Norms.L2Operator Classical

private theorem digit_l1 {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (M : Finset Sweep.Site) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (∑ w : Row (block k M), |bitMass (data (sample n)) w - bitMass (data ν) w|) ≤ η := by
  filter_upwards [Recovery.Plane.Hole.Volume.eventually_digits hν M hη] with n hn k
  let a (w : Row (block k M)) := bitMass (data (sample n)) w - bitMass (data ν) w
  let f (w : Row (block k M)) : ℝ := if 0 ≤ a w then 1 else -1
  have hf (w : Row (block k M)) : |f w| ≤ 4 := by
    dsimp only [f]
    split <;> norm_num
  have he (w : Row (block k M)) : a w * f w = |a w| := by
    change a w * (if 0 ≤ a w then 1 else -1) = |a w|
    by_cases hw : 0 ≤ a w
    · rw [ite_eq_left hw,mul_one,abs_of_nonneg hw]
    · rw [ite_eq_right hw,mul_neg_one,abs_of_nonpos (le_of_not_ge hw)]
  have h := (abs_le.mp (hn k f hf)).2
  rw [← sum_sub_distrib] at h
  simp only [← sub_mul,show ∀ w, (bitMass (data (sample n)) w - bitMass (data ν) w) * f w =
    |bitMass (data (sample n)) w - bitMass (data ν) w| from he] at h
  exact h

private theorem root_stateAt {ν : ProbabilityMeasure Config} {D : Finset Bit} :
    Transfer.stateAt (data ν) D =
      WithLp.toLp 2 (fun w : Row D => (√(ν.toMeasure.real (hit w)) : ℂ)) := by
  ext w
  change (√(bitMass (data ν) w) : ℂ) = (√(ν.toMeasure.real (hit w)) : ℂ)
  rw [bitMass,row_weight]

set_option maxHeartbeats 1200000 in
theorem transfer {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (u : Light.Plane.Whole ν)
    (hu : ∀ᵐ σ ∂ν.toMeasure, ∃ t : ℝ, 0 ≤ t ∧ u.val σ = (t : ℂ))
    {A : Config → ℝ} (hA : ∀ D : Set Config, MeasurableSet[Recovery.Plane.face] D →
      (∫ σ in D, ‖u.val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, A σ ∂ν.toMeasure)
    (Y : Finset Sweep.Site) {B δ ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (h : ∀ᶠ H : ℕ in atTop, ∃ hs : Y ⊆ layer H, ∀ᶠ k : ℕ in atTop,
      ∃ T : Matrix (Row (block k Y)) (Row (block k Y)) ℂ, ‖T‖ ≤ B ∧
        ‖Light.Wave.onRegion (block_mono le_rfl hs) T
          (WithLp.toLp 2 fun w => (√(ν.toMeasure.real (hit w)) : ℂ)) -
          WithLp.toLp 2 (fun w => (√(∫ σ in hit w, A σ ∂ν.toMeasure) : ℂ))‖ ≤ δ) :
    ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∃ hs : block k Y ⊆ Light.Patch.total (i,n,k),
        ∃ T : Matrix (Row (block k Y)) (Row (block k Y)) ℂ, ‖T‖ ≤ B ∧
          ‖Light.Wave.onRegion hs T (Light.Wave.state.val (i,n,k)) -
            Light.Plane.restrict ν (i,n,k) u‖ ≤ δ+ε := by
  let ζ := ε/4
  have hζ : 0 < ζ := div_pos hε (by norm_num)
  obtain ⟨s,f,hf₀,hwave,hpart⟩ := root hν u hu hA hζ
  let F := 1+∑ w : Row s, |f w|
  have hF : 0 < F := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun w _ => abs_nonneg (f w))
  have hf (w : Row s) : |f w| ≤ F :=
    (single_le_sum (fun z _ => abs_nonneg (f z)) (mem_univ w)).trans
      (le_add_of_nonneg_left zero_le_one)
  let τ := ε / (4*(B+F))
  have hBF : 0 < B+F := add_pos_of_nonneg_of_pos hB hF
  have hτ : 0 < τ := div_pos hε (mul_pos (by norm_num) hBF)
  let ξ := (τ^2/2)^2
  have hξ : 0 < ξ := sq_pos_of_pos (div_pos (sq_pos_of_pos hτ) (by norm_num))
  have hξ' : √(2*√ξ) = τ := by
    change √(2*√((τ^2/2)^2)) = τ
    rw [Real.sqrt_sq (by positivity : 0 ≤ τ^2/2),show 2*(τ^2/2) = τ^2 by ring,
      Real.sqrt_sq hτ.le]
  have herr : (B+F)*(τ+τ) = ε/2 := by
    dsimp only [τ]
    field_simp
    ring
  have hsites := Scaling.Equator.Plane.Limit.eventually_layer (s.image Prod.fst)
  obtain ⟨H,⟨hCmi,hH⟩,hsite⟩ :=
    (((Recovery.Plane.Hole.Remote.eventually_cmi hν Y hξ).and h).and hsites).exists
  obtain ⟨hY,hT⟩ := hH
  have es : ∀ᶠ k : ℕ in atTop, s ⊆ block k (layer H) := by
    refine (eventually_all_finset s).mpr fun b hb => ?_
    filter_upwards [eventually_gt_atTop b.2] with k hk
    exact mem_block.mpr ⟨hsite (mem_image_of_mem _ hb),hk⟩
  intro i
  filter_upwards [hCmi.2,digit_l1 hν (layer H) (sq_pos_of_pos hτ),hwave i] with n hn hn' hw
  obtain ⟨hW,hC⟩ := hn
  filter_upwards [hC,hT,es,hw] with k hk hT' hs hw'
  obtain ⟨T,hT₀,hT₁⟩ := hT'
  obtain ⟨_,hread⟩ := hw'
  let W := block k (layer H)
  let D := Light.Patch.total (i,n,k)
  let hy : block k Y ⊆ W := block_mono le_rfl hY
  let hD : W ⊆ D := block_mono le_rfl hW
  let μ := data (sample n)
  let v := Transfer.stateAt (data ν) W
  let v' := Transfer.amplitude fun w : Row W => ∫ σ in hit w, A σ ∂ν.toMeasure
  let ψ := Light.Wave.state.val (i,n,k)
  have hψ : Transfer.stateAt μ D = ψ := by
    ext w
    rfl
  have hsqrt : ‖v'-Transfer.read hs f v‖ ≤ ζ := by
    apply (sq_le_sq₀ (norm_nonneg _) hζ.le).mp
    rw [EuclideanSpace.norm_sq_eq]
    refine (sum_congr rfl fun w _ => ?_).le.trans (hpart W hs)
    change ‖(√(∫ σ in hit w, A σ ∂ν.toMeasure) : ℂ) -
      (f (Light.Wave.restrictBits hs w) : ℂ) * (√(bitMass (data ν) w) : ℂ)‖^2 = _
    rw [bitMass,row_weight,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  have hlocal : ‖Light.Wave.onRegion hy T v - Transfer.read hs f v‖ ≤ δ+ζ := by
    have he : ‖Light.Wave.onRegion hy T v - v'‖ ≤ δ := by
      rw [show v = Transfer.stateAt (data ν) W from rfl,root_stateAt]
      exact hT₁
    exact (norm_sub_le_norm_sub_add_norm_sub _ v' _).trans (add_le_add he hsqrt)
  have hinfo : cmi (Scaling.Equator.Prior.Square.shannon μ) (block k Y)
      (W \ block k Y) (D \ W) ≤ ξ := by
    simpa only [block_sdiff] using hk
  have hfull := Transfer.finite_step μ (data ν) hy hD hs T f hB hF.le hT₀ hf (hn' k) hinfo
  rw [hψ,Real.sqrt_sq hτ.le,hξ',herr] at hfull
  refine ⟨hy.trans hD,T,hT₀,?_⟩
  let w := Transfer.read (hs.trans hD) f ψ
  have htarget : ‖w-Light.Plane.restrict ν (i,n,k) u‖ ≤ ζ := by
    rw [norm_sub_rev]
    exact hread
  calc
    _ ≤ ‖Light.Wave.onRegion (hy.trans hD) T ψ - w‖ +
        ‖w-Light.Plane.restrict ν (i,n,k) u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ+ζ+ε/2+ζ := add_le_add (hfull.trans (add_le_add hlocal le_rfl)) htarget
    _ = _ := by dsimp only [ζ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
