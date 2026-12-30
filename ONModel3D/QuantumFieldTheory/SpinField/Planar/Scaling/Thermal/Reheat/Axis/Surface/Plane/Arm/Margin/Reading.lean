module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed temperature a single finite reading approximates the
conditional table simultaneously for all sufficiently large volumes
and digit depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Loop.Time
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm.Margin (eventually_block record_data restrict_value)

local notation "Bits" => UniqueCFT.Entropy.Pattern
local notation "Ω" => SpinConfiguration 2

theorem restrict_reading (β : Band)
    (b : Hole.Reading) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Hole.Reading, (∀ j ∈ c.s, j.1 ∈ Equator.Plane.layer M) ∧
      ∀ᶠ n : ℕ in atTop, ∃ hsub : Equator.Plane.layer M ⊆ Equator.Plane.layer n,
        ∀ᶠ k : ℕ in atTop, ∀ f : Bits (Equator.Plane.block k (Equator.Plane.layer M)) → ℂ,
          (∀ w, ‖f w‖ ≤ 1) →
          ‖∑ w : Bits (Equator.Plane.block k (Equator.Plane.layer n)),
            UniqueCFT.Entropy.weight (Equator.Plane.data (sample β n)) w •
              (f (Light.Wave.restrictBits (Equator.Plane.block_mono le_rfl hsub) w) *
                ((b.wave (0,n,k) w-c.wave (0,n,k) w : ℝ) : ℂ))‖ ≤ ε := by
  let η := ε/4
  have hη : 0 < η := by positivity
  obtain ⟨c,hc,htest⟩ := restrict_value (XY.freeState β) b (Equator.Plane.layer M) hη
  let A := Equator.Plane.layer M ∪ b.s.image Prod.fst ∪ c.s.image Prod.fst
  have hm : Equator.Plane.layer M ⊆ A :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hbA : ∀ j ∈ b.s, j.1 ∈ A := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
  have hcA : ∀ j ∈ c.s, j.1 ∈ A := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  refine ⟨c,hc,?_⟩
  filter_upwards [Equator.Plane.Limit.eventually_layer A,Opening.Buffer.eventually_digits β A hη] with n hn hv
  let hsub := hm.trans hn
  refine ⟨hsub,?_⟩
  filter_upwards [eventually_block b.s A hbA,eventually_block c.s A hcA] with k hb hc f hf
  let hM := Equator.Plane.block_mono (le_refl k) hm
  let hN := Equator.Plane.block_mono (le_refl k) hsub
  have hBn : b.s ⊆ Light.Patch.total (0,n,k) := hb.trans (Equator.Plane.block_mono le_rfl hn)
  have hCn : c.s ⊆ Light.Patch.total (0,n,k) := hc.trans (Equator.Plane.block_mono le_rfl hn)
  have hreal (g : Bits (Equator.Plane.block k (Equator.Plane.layer M)) → ℝ) (hg : ∀ w, |g w| ≤ 1) :
      |∑ w : Bits (Equator.Plane.block k (Equator.Plane.layer n)), UniqueCFT.Entropy.weight (Equator.Plane.data (sample β n)) w *
        (g (Light.Wave.restrictBits hN w)*(b.wave (0,n,k) w-c.wave (0,n,k) w))| ≤ 2*η := by
    let G σ := g (readPattern (Equator.Plane.block k (Equator.Plane.layer M)) (Equator.Plane.word σ)) *
      (b.value σ-c.value σ)
    let F (w : Bits (Equator.Plane.block k A)) :=
      g (Light.Wave.restrictBits hM w) *
        (b.f (Light.Wave.restrictBits hb w)-c.f (Light.Wave.restrictBits hc w))
    have hF (w : Bits (Equator.Plane.block k A)) : |F w| ≤ 4 := by
      dsimp only [F]
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans ?_
      have h₁ := b.le_one (Light.Wave.restrictBits hb w)
      have h₂ := c.le_one (Light.Wave.restrictBits hc w)
      exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))
    have htail := hv k F hF
    rw [record_data,record_data] at htail
    change |(∫ σ, G σ ∂(sample β n).toMeasure) - (∫ σ, G σ ∂(XY.freeState β).toMeasure)| ≤ η at htail
    have hcenter : |∫ σ, G σ ∂(XY.freeState β).toMeasure| ≤ η := htest k g hg
    let R (w : Bits (Equator.Plane.block k (Equator.Plane.layer n))) :=
      g (Light.Wave.restrictBits hN w)*(b.wave (0,n,k) w-c.wave (0,n,k) w)
    change |∑ w, UniqueCFT.Entropy.weight (Equator.Plane.data (sample β n)) w*R w| ≤ _
    rw [record_data]
    have he (σ : Ω) : R (readPattern _ (Equator.Plane.word σ)) = G σ := by
      dsimp only [R, G]
      rw [Hole.Reading.wave,dite_eq_left hBn,Hole.Reading.wave,dite_eq_left hCn]
      rfl
    simp only [he]
    have htriangle (x y : ℝ) : |x| ≤ |x-y|+|y| := by
      simpa only [sub_add_cancel] using abs_add_le (x-y) y
    exact (htriangle _ _).trans ((add_le_add htail hcenter).trans_eq (by ring))
  let z := ∑ w : Bits (Equator.Plane.block k (Equator.Plane.layer n)), UniqueCFT.Entropy.weight (Equator.Plane.data (sample β n)) w •
    (f (Light.Wave.restrictBits hN w)*((b.wave (0,n,k) w-c.wave (0,n,k) w : ℝ):ℂ))
  have hzr : |z.re| ≤ 2*η := by
    change |Complex.reCLM z| ≤ _
    rw [show Complex.reCLM z = ∑ w : Bits (Equator.Plane.block k (Equator.Plane.layer n)),
      UniqueCFT.Entropy.weight (Equator.Plane.data (sample β n)) w*((f (Light.Wave.restrictBits hN w)).re *
        (b.wave (0,n,k) w-c.wave (0,n,k) w)) by
      simp only [z,map_sum,map_smul,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,smul_eq_mul]]
    exact hreal (fun w => (f w).re) fun w => (Complex.abs_re_le_norm _).trans (hf w)
  have hzi : |z.im| ≤ 2*η := by
    change |Complex.imCLM z| ≤ _
    rw [show Complex.imCLM z = ∑ w : Bits (Equator.Plane.block k (Equator.Plane.layer n)),
      UniqueCFT.Entropy.weight (Equator.Plane.data (sample β n)) w*((f (Light.Wave.restrictBits hN w)).im *
        (b.wave (0,n,k) w-c.wave (0,n,k) w)) by
      simp only [z,map_sum,map_smul,Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add,smul_eq_mul]]
    exact hreal (fun w => (f w).im) fun w => (Complex.abs_im_le_norm _).trans (hf w)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans ((add_le_add hzr hzi).trans_eq (by dsimp [η]; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin
end
