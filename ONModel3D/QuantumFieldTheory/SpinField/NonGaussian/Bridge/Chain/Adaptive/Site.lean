module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Time

/-! Two legs from a panel to one of its sites, bounded at every site. In the free state the sum does not depend on the site, so it is at most its mean over a larger panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Filter Threshold QFTInfra.Foundation
open Critical (slidingConstant slidingConstant_pos mem_box_norm)
open Prediction (observedSites mem_observedSites)
open Relative (Pristine points duration duration_pos)
open Relative.Probe (frame frame_mem frame_span first first_full lifted_points)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem frame_count (o : Site) (v : ℕ) : ((frame o v).card:ℝ) = 32^3*((2:ℝ)^v)^3 := by
  rw [frame,Relative.block,Encounter.cube_card,pow_add]
  push_cast
  ring

theorem fourPoint_sign (hν : IsFreeBoundaryState betaChi ν) (x a b : Site) : 0 ≤ fourPoint ν x x a b := by
  rw [StatisticalMechanics.free_unique hν free_at_chi]
  exact fourPoint_nonneg betaChi_pos.le ..

/-- One start vertex in the free state, for a panel four times as large. -/
theorem first_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℕ) (x : Site), x ∈ frame 0 (v+2) →
      first ν x (frame 0 (v+2)) (frame 0 (v+2)) ≤ C * duration ν ρ v * boxSum ν (2^v) := by
  obtain ⟨C,hC,hp⟩ := Relative.powers hν hρ hρ' 7 1
  have hs := slidingConstant_pos
  refine ⟨C*(slidingConstant*128^2),by positivity,fun v x hx => ?_⟩
  refine le_of_tendsto (Relative.Probe.tendsto_first hν x _ _) ?_
  filter_upwards [Lattice.pristine_one hν 0 (v+2)] with Λ ⟨h0,hf,hpr⟩
  let D := observedSites Λ (frame 0 (v+2))
  have hD : points D = frame 0 (v+2) := lifted_points hf
  let a : ↥Λ := ⟨x,hf hx⟩
  have hd := duration_pos hν ρ v
  have h₁ := hp h0 (q := 1) zero_le_one le_rfl hpr (hD.trans (by rw [frame,show 5+(v+2) = 7+v by omega]))
    (Finset.Subset.refl D) (Finset.Subset.refl D) a
  simp only [pow_one] at h₁
  have he : ∑ b ∈ D, Marked.total (freeGraph betaChi_pos.le Λ) 1 a b
      (fun r => ENNReal.ofReal (Marked.unitTime D (duration ν ρ v) r)) =
        ENNReal.ofReal (Trial.markMass (freeGraph betaChi_pos.le Λ) 1 a D D / duration ν ρ v) :=
    Marked.row_first _ zero_le_one le_rfl a D (fun _ _ => rfl) hd
  rw [he] at h₁
  have hn : 0 ≤ ∑ b ∈ D, response (freeGraph betaChi_pos.le Λ) 1 a b :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  have h₂ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h₁
  rw [div_le_iff₀ hd,first_full a D D,hD] at h₂
  have h₃ : ∑ b ∈ D, response (freeGraph betaChi_pos.le Λ) 1 a b ≤ slidingConstant*128^2*boxSum ν (2^v) := by
    have hb := sum_response_le hν (q := 1) le_rfl a (s := D) (R := 32*2^(v+2)) fun b hb =>
      frame_span hx ((mem_observedSites ..).mp hb)
    refine hb.trans ?_
    have := NearLeg.box_multiple hν (by positivity : 0 < 2^v) (by norm_num : 0 < 128)
    rw [show 32*2^(v+2) = 128*2^v by ring]
    exact_mod_cast this
  refine h₂.trans ?_
  have := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ C*duration ν ρ v)
  linarith only [this]

/-- The sum over both legs at the origin of the free state. -/
theorem site_free (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℕ, ∑ a ∈ box (32*2^v), ∑ b ∈ box (32*2^v), fourPoint ν 0 0 a b / 2 ≤
      C * duration ν ρ v * boxSum ν (2^v) := by
  obtain ⟨C,hC,hc⟩ := first_bound hν hρ hρ'
  refine ⟨64*C,by positivity,fun v => ?_⟩
  set P := ∑ a ∈ box (32*2^v), ∑ b ∈ box (32*2^v), fourPoint ν 0 0 a b / 2
  let D := frame 0 (v+2)
  have hn (y a b : Site) : 0 ≤ fourPoint ν y y a b / 2 := div_nonneg (fourPoint_sign hν y a b) zero_le_two
  have hinj (y : Site) : Set.InjOn (fun a : Site => a + y) (box (32*2^v)) := fun _ _ _ _ h => add_right_cancel h
  have hmem (y : Site) (hy : y ∈ frame 0 v) (a : Site) (ha : a ∈ box (32*2^v)) : a + y ∈ D := by
    rw [frame_mem] at hy ⊢
    intro j
    have h₁ := hy j
    have h₂ := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp ha j
    have h₃ : 0 < 2^v := by positivity
    simp only [Pi.add_apply,Pi.zero_apply,sub_zero] at h₁ ⊢
    rw [show 16*2^(v+2) = 64*2^v by ring]
    push_cast at h₁ h₂ ⊢
    have h₄ : (0:ℤ) < 2^v := by positivity
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₄]
  have hone (y : Site) (hy : y ∈ frame 0 v) : P ≤ ∑ a ∈ D, ∑ b ∈ D, fourPoint ν y y a b / 2 := by
    have ht (a b : Site) : fourPoint ν 0 0 a b = fourPoint ν y y (a+y) (b+y) := by
      rw [StatisticalMechanics.free_unique hν free_at_chi]
      have := Residence.fourPoint_translate (β := betaChi) 0 0 a b y
      rw [zero_add] at this
      exact this.symm
    calc P = ∑ a ∈ box (32*2^v), ∑ b ∈ box (32*2^v), fourPoint ν y y (a+y) (b+y) / 2 := by simp only [P,ht]
      _ = ∑ a ∈ (box (32*2^v)).image (· + y), ∑ b ∈ (box (32*2^v)).image (· + y), fourPoint ν y y a b / 2 := by
        rw [Finset.sum_image (hinj y)]
        exact Finset.sum_congr rfl fun a _ =>
          (Finset.sum_image (f := fun b => fourPoint ν y y (a+y) b / 2) (hinj y)).symm
      _ ≤ _ := by
        have hsub : (box (32*2^v)).image (· + y) ⊆ D := fun z hz => by
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
          exact hmem y hy a ha
        exact (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hn y a b).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => Finset.sum_nonneg fun b _ => hn y a b)
  have h₁ : ((frame 0 v).card:ℝ) * P ≤ ∑ y ∈ D, ∑ a ∈ D, ∑ b ∈ D, fourPoint ν y y a b / 2 := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_le_sum hone).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      fun y _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hn y a b)
    have := hmem y hy 0 (mem_box_norm.mpr (by rw [norm_zero]; positivity))
    rwa [zero_add] at this
  have h₂ : ∑ y ∈ D, ∑ a ∈ D, ∑ b ∈ D, fourPoint ν y y a b / 2 ≤
      (D.card:ℝ) * (C * duration ν ρ v * boxSum ν (2^v)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [Finset.sum_comm]
    exact hc v a ha
  have h₃ := h₁.trans h₂
  rw [frame_count,frame_count] at h₃
  have hV : (0:ℝ) < 32^3*((2:ℝ)^v)^3 := by positivity
  refine le_of_mul_le_mul_left (h₃.trans_eq ?_) hV
  ring

/-- Two legs from the panel to one of its sites, for all radii. -/
theorem site_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {o : Site} {v : ℕ}, (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 →
      ∀ y ∈ observedSites Λ (frame o v), ∑ a ∈ observedSites Λ (frame o v), ∑ b ∈ observedSites Λ (frame o v),
        pairResponse (freeGraph betaChi_pos.le Λ) q a b y / 2 ≤ C * duration ν ρ v * boxSum ν (2^v) := by
  obtain ⟨C,hC,hc⟩ := site_free hν hρ hρ'
  refine ⟨C,hC,fun {Λ q o v} h0 hq hu y hy => ?_⟩
  have hy' := (mem_observedSites ..).mp hy
  have hn (a b : Site) : 0 ≤ fourPoint ν 0 0 a b / 2 := div_nonneg (fourPoint_sign hν 0 a b) zero_le_two
  have hp (a b : ↥Λ) : pairResponse (freeGraph betaChi_pos.le Λ) q a b y / 2 ≤
      fourPoint ν 0 0 (a.val-y.val) (b.val-y.val) / 2 := by
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    refine (pairResponse_mono _ hq hu a b y).trans ((Relative.pair_le h0 le_rfl a b y rfl).trans ?_)
    rw [Pi.one_apply,Real.sqrt_one,one_mul]
    refine (Relative.visit_full hν le_rfl h0 y.property a.property b.property).trans_eq ?_
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact Residence.fourPoint_center ..
  have hin (a : ↥Λ) (ha : a ∈ observedSites Λ (frame o v)) : a.val - y.val ∈ box (32*2^v) :=
    frame_span hy' ((mem_observedSites ..).mp ha)
  have hinj : Set.InjOn (fun a : ↥Λ => a.val - y.val) (observedSites Λ (frame o v)) :=
    fun _ _ _ _ h => Subtype.ext (sub_left_injective h)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hp a b).trans (le_trans ?_ (hc v))
  have hsub : (observedSites Λ (frame o v)).image (fun a : ↥Λ => a.val - y.val) ⊆ box (32*2^v) := fun z hz => by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact hin a ha
  calc _ = ∑ a ∈ (observedSites Λ (frame o v)).image (fun a : ↥Λ => a.val - y.val),
        ∑ b ∈ (observedSites Λ (frame o v)).image (fun a : ↥Λ => a.val - y.val), fourPoint ν 0 0 a b / 2 := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun a _ => (Finset.sum_image (f := fun b => fourPoint ν 0 0 (a.val-y.val) b / 2) hinj).symm
    _ ≤ _ := (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hn a b).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => Finset.sum_nonneg fun b _ => hn a b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end