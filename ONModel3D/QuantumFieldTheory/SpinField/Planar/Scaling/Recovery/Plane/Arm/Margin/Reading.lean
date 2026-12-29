module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Reading.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample

/-! The bounded residual estimate holds uniformly on all sufficiently fine finite tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator
open Scaling.Equator.Loop.Time
open Scaling.Selection.Network.Eliminate.Origin.Outside (record_integral)

local notation "Bits" => UniqueCFT.Entropy.Pattern
local notation "Ω" => SpinConfiguration 2

private theorem eventually_block (s : Finset Plane.Bit) (A : Finset Sweep.Site)
    (hs : ∀ j ∈ s, j.1 ∈ A) :
    ∀ᶠ k : ℕ in atTop, s ⊆ Plane.block k A := by
  refine (eventually_all_finset s).mpr fun j hj => ?_
  exact (eventually_gt_atTop j.2).mono fun k hk => Plane.mem_block.mpr ⟨hs j hj,hk⟩

private theorem record_data (ν : ProbabilityMeasure Ω) (D : Finset Plane.Bit) (f : Bits D → ℝ) :
    (∑ w : Bits D, UniqueCFT.Entropy.weight (Plane.data ν) w * f w) =
      ∫ σ, f (readPattern D (Plane.word σ)) ∂ν.toMeasure :=
  record_integral (Plane.data ν)
    ⟨Plane.measurable_word,by rw [Plane.data,ProbabilityMeasure.toMeasure_map]⟩ D f

/-- The same finite reading works at every sufficiently large sample and digit depth.
The pairing is uniform over all unit complex tests on the fixed plane window. -/
theorem restrict_reading {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (b : Hole.Reading) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Hole.Reading, (∀ j ∈ c.s, j.1 ∈ Plane.layer M) ∧
      ∀ᶠ n : ℕ in atTop, ∃ hsub : Plane.layer M ⊆ Plane.layer n,
        ∀ᶠ k : ℕ in atTop, ∀ f : Bits (Plane.block k (Plane.layer M)) → ℂ,
          (∀ w, ‖f w‖ ≤ 1) →
          ‖∑ w : Bits (Plane.block k (Plane.layer n)),
            UniqueCFT.Entropy.weight (Plane.data (Plane.sample n)) w •
              (f (Light.Wave.restrictBits (Plane.block_mono le_rfl hsub) w) *
                ((b.wave (0,n,k) w-c.wave (0,n,k) w : ℝ) : ℂ))‖ ≤ ε := by
  let η := ε/4
  have hη : 0 < η := by positivity
  obtain ⟨c,hc,htest⟩ := restrict_value ν b (Plane.layer M) hη
  let A := Plane.layer M ∪ b.s.image Prod.fst ∪ c.s.image Prod.fst
  have hm : Plane.layer M ⊆ A :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hbA : ∀ j ∈ b.s, j.1 ∈ A := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
  have hcA : ∀ j ∈ c.s, j.1 ∈ A := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  refine ⟨c,hc,?_⟩
  filter_upwards [Plane.Limit.eventually_layer A,Hole.Volume.eventually_digits hν A hη] with n hn hv
  let hsub := hm.trans hn
  refine ⟨hsub,?_⟩
  filter_upwards [eventually_block b.s A hbA,eventually_block c.s A hcA] with k hb hc f hf
  let hM := Plane.block_mono (le_refl k) hm
  let hN := Plane.block_mono (le_refl k) hsub
  have hBn : b.s ⊆ Light.Patch.total (0,n,k) := hb.trans (Plane.block_mono le_rfl hn)
  have hCn : c.s ⊆ Light.Patch.total (0,n,k) := hc.trans (Plane.block_mono le_rfl hn)
  have hreal (g : Bits (Plane.block k (Plane.layer M)) → ℝ) (hg : ∀ w, |g w| ≤ 1) :
      |∑ w : Bits (Plane.block k (Plane.layer n)), UniqueCFT.Entropy.weight (Plane.data (Plane.sample n)) w *
        (g (Light.Wave.restrictBits hN w)*(b.wave (0,n,k) w-c.wave (0,n,k) w))| ≤ 2*η := by
    let G σ := g (readPattern (Plane.block k (Plane.layer M)) (Plane.word σ)) *
      (b.value σ-c.value σ)
    let F (w : Bits (Plane.block k A)) :=
      g (Light.Wave.restrictBits hM w) *
        (b.f (Light.Wave.restrictBits hb w)-c.f (Light.Wave.restrictBits hc w))
    have hF (w : Bits (Plane.block k A)) : |F w| ≤ 4 := by
      dsimp only [F]
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans ?_
      have h₁ := b.le_one (Light.Wave.restrictBits hb w)
      have h₂ := c.le_one (Light.Wave.restrictBits hc w)
      exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))
    have htail := hv k F hF
    rw [record_data,record_data] at htail
    change |(∫ σ, G σ ∂(Plane.sample n).toMeasure) - (∫ σ, G σ ∂ν.toMeasure)| ≤ η at htail
    have hcenter : |∫ σ, G σ ∂ν.toMeasure| ≤ η := htest k g hg
    let R (w : Bits (Plane.block k (Plane.layer n))) :=
      g (Light.Wave.restrictBits hN w)*(b.wave (0,n,k) w-c.wave (0,n,k) w)
    change |∑ w, UniqueCFT.Entropy.weight (Plane.data (Plane.sample n)) w*R w| ≤ _
    rw [record_data]
    have he (σ : Ω) : R (readPattern _ (Plane.word σ)) = G σ := by
      dsimp only [R, G]
      rw [Hole.Reading.wave,dite_eq_left hBn,Hole.Reading.wave,dite_eq_left hCn]
      rfl
    simp only [he]
    have htriangle (x y : ℝ) : |x| ≤ |x-y|+|y| := by
      simpa only [sub_add_cancel] using abs_add_le (x-y) y
    exact (htriangle _ _).trans ((add_le_add htail hcenter).trans_eq (by ring))
  let z := ∑ w : Bits (Plane.block k (Plane.layer n)), UniqueCFT.Entropy.weight (Plane.data (Plane.sample n)) w •
    (f (Light.Wave.restrictBits hN w)*((b.wave (0,n,k) w-c.wave (0,n,k) w : ℝ):ℂ))
  have hzr : |z.re| ≤ 2*η := by
    change |Complex.reCLM z| ≤ _
    rw [show Complex.reCLM z = ∑ w : Bits (Plane.block k (Plane.layer n)),
      UniqueCFT.Entropy.weight (Plane.data (Plane.sample n)) w*((f (Light.Wave.restrictBits hN w)).re *
        (b.wave (0,n,k) w-c.wave (0,n,k) w)) by
      simp only [z,map_sum,map_smul,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,smul_eq_mul]]
    exact hreal (fun w => (f w).re) fun w => (Complex.abs_re_le_norm _).trans (hf w)
  have hzi : |z.im| ≤ 2*η := by
    change |Complex.imCLM z| ≤ _
    rw [show Complex.imCLM z = ∑ w : Bits (Plane.block k (Plane.layer n)),
      UniqueCFT.Entropy.weight (Plane.data (Plane.sample n)) w*((f (Light.Wave.restrictBits hN w)).im *
        (b.wave (0,n,k) w-c.wave (0,n,k) w)) by
      simp only [z,map_sum,map_smul,Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add,smul_eq_mul]]
    exact hreal (fun w => (f w).im) fun w => (Complex.abs_im_le_norm _).trans (hf w)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans ((add_le_add hzr hzi).trans_eq (by dsimp [η]; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
