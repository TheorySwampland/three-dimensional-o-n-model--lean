module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Readout
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Identification of a contracted coefficient array with the integral of
its local complex factors. The input moment identity concerns only a
single choice of occupied ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

variable {ι κ Ω : Type} [DecidableEq ι] {τ : ι ↪ ι} {R s : Finset ι}
variable {U : κ → Finset ι} {b : Finset κ}

theorem prod_free (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hs : s ⊆ b.biUnion U)
    (R : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ s \ R, x i) = ∏ k ∈ b, ∏ i ∈ (s ∩ U k) \ R, x i := by
  have h : (s \ R) ∩ b.biUnion U = s \ R :=
    Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans hs)
  rw [Finset.inter_biUnion] at h
  have hp : (b : Set κ).PairwiseDisjoint (fun k => (s \ R) ∩ U k) :=
    fun i _ j _ hij => (hd i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [← h,Finset.prod_biUnion hp]
  refine Finset.prod_congr rfl fun k _ => ?_
  have he : (s \ R) ∩ U k = (s ∩ U k) \ R := by
    ext i
    simp [and_assoc,and_left_comm,and_comm]
  rw [he]

def factor (R U : Finset ι) (w : Poly ι) (x : ι → ℝ)
    (H : Finset ι → Ω → ℂ) (ω : Ω) : ℂ :=
  ∑ s ∈ U.powerset, (w s : ℂ) * (H s ω * ((∏ i ∈ s \ R, x i : ℝ) : ℂ))

theorem prod_factor (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (b : Finset κ)
    (w : κ → Poly ι) (R : Finset ι) (x : ι → ℝ) (H : κ → Finset ι → Ω → ℂ) (ω : Ω) :
    (∏ k ∈ b, factor R (U k) (w k) x (H k) ω) =
      ∑ s ∈ (b.biUnion U).powerset, (blocks U w b s : ℂ) *
        ((∏ k ∈ b, H k (s ∩ U k) ω) * ((∏ i ∈ s \ R, x i : ℝ) : ℂ)) := by
  let h := fun k s => H k s ω * ((∏ i ∈ s \ R, x i : ℝ) : ℂ)
  change (∏ k ∈ b, ∑ s ∈ (U k).powerset, Complex.ofRealHom.toMonoidHom (w k s) * h k s) = _
  rw [← sum_blocks_mul hd w b _ h]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [prod_free hd (Finset.mem_powerset.mp hs),Complex.ofReal_prod]
  unfold h
  rw [Finset.prod_mul_distrib]
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_factor (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (w : κ → Poly ι) (x : ι → ℝ) (H : κ → Finset ι → Ω → ℂ) (f : Poly ι)
    (hi : ∀ s ⊆ b.biUnion U, Integrable (fun ω => ∏ k ∈ b, H k (s ∩ U k) ω) μ)
    (hm : ∀ s ⊆ b.biUnion U, (∫ ω, ∏ k ∈ b, H k (s ∩ U k) ω ∂μ) = f ((R \ s).map τ)) :
    (∫ ω, ∏ k ∈ b, factor R (U k) (w k) x (H k) ω ∂μ) =
      readout τ R (b.biUnion U) f (blocks U w b) x := by
  simp_rw [prod_factor hd b w R x H]
  rw [integral_finsetSum _ (fun s hs => ((hi s (Finset.mem_powerset.mp hs)).mul_const _).const_mul _),
    readout,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [integral_const_mul,integral_mul_const,hm s (Finset.mem_powerset.mp hs),
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem ray_integral [Fintype ι] {d : ℕ} {e : κ → ℕ} {w : κ → Poly ι}
    {f : Poly ι} {a r : ι → ℝ} {H : κ → Finset ι → Ω → ℂ}
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hr : R ⊆ b.biUnion U) (hl : Disjoint (b.biUnion U) (R.map τ))
    (hf : Regular d f) (hg : ∀ k, Regular (e k) (w k))
    (hs : Supported (R.map τ) f) (ht : ∀ k, Supported (U k) (w k))
    (hk : R.card ≤ d + ∑ k ∈ b, e k) (hr0 : 0 ≤ r) (ha0 : 0 ≤ a)
    (hr' : ∀ i ∉ b.biUnion U \ R, r i = 0) (ha' : ∀ i ∉ b.biUnion U \ R, a i = 0)
    (hi : ∀ s ⊆ b.biUnion U, Integrable (fun ω => ∏ k ∈ b, H k (s ∩ U k) ω) μ)
    (hm : ∀ s ⊆ b.biUnion U, (∫ ω, ∏ k ∈ b, H k (s ∩ U k) ω ∂μ) = f ((R \ s).map τ)) :
    RayBound (fun t : ℝ => (∫ ω, ∏ k ∈ b,
      factor R (U k) (w k) (r + t • a) (H k) ω ∂μ).re) := by
  simp_rw [integral_factor hd w _ H f hi hm,Complex.ofReal_re]
  exact ray_readout hr hl hf (regular_blocks hd ht hg b) hs (supported_blocks U w b)
    hk hr0 ha0 hr' ha'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
