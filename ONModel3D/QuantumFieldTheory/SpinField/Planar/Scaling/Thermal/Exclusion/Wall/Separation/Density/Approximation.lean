module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Span

/-! Approximate a strong plane prediction by finite sums of lower
insertions. The admissibility condition on one reading can include
its allowed support and any vanishing tests already proved for it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory
open Selection.Threshold (Fiber level)
open Detection.Mixing (RegularHeat)
open Detection.Positive.Cross (Space)
open Detection.Positive.Transfer (plane)
open Delete.Exterior (Motion)
open scoped Topology

variable {P : Fiber} {ι : Type*} {l : Filter ι} {C : Detection.Positive.Cross.Frame P l}
    [CompleteSpace P.E] {t : ℝ} {S : Motion P} {Y : ι → Reading} {y : P.E}
    {A : (ι → Reading) → Prop}

/-- The prediction agrees with a strong representative of a physical
vector. This allows multiplying the lower source by a fixed plane score. -/
def Represents (C : Detection.Positive.Cross.Frame P l) (Y : ι → Reading) (y : P.E) : Prop :=
  ∃ v : ι → Space, (∀ᶠ i in l, ⇑(v i) =ᵐ[vacuum] predictOld (plane 0) (Y i)) ∧
    Tendsto (fun i => dist (v i) (C.lift i y)) l (𝓝 0)

/-- A single energy mode may use a different preparation at each
accuracy. No joint bound over the labels is needed. -/
def Modes (C : Detection.Positive.Cross.Frame P l) (S : Motion P) (t : ℝ) (A : (ι → Reading) → Prop) : Prop :=
  ∀ e, ∀ x ∈ level P.heat e, ∀ δ > (0:ℝ), ∃ (Z : ι → Reading) (w : ι → Space),
    A Z ∧ ∀ᶠ i in l, ⇑(w i) =ᵐ[vacuum] predictOld (plane 0) (Z i) ∧
      dist (w i) (C.lift i (S.terminal (2*t) x)) < δ

def Approximates (l : Filter ι) (Y : ι → Reading) (A : (ι → Reading) → Prop) : Prop :=
  ∀ ε > (0:ℝ), ∃ (r : ℕ) (Z : Fin r → ι → Reading),
    (∀ᶠ i in l, (∫ σ, (predictOld (plane 0) (Y i) σ -
      ∑ k, predictOld (plane 0) (Z k i) σ)^2 ∂vacuum) < ε) ∧ ∀ k, A (Z k)

private theorem sum_error {r : ℕ} {δ : ℝ} {v w : Fin r → Space} (hd : 0 < δ)
    (h : ∀ k, dist (w k) (v k) < δ / (r+1)) :
    dist (∑ k, v k) (∑ k, w k) < δ := by
  rw [dist_comm,dist_eq_norm,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans_lt ((Finset.sum_le_sum
    (fun k _ => (dist_eq_norm ..).symm.trans_le (h k).le)).trans_lt ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

theorem Represents.approximate (hy : Represents C Y y)
    (hh : RegularHeat P) (ht : 0 < t) (hm : Modes C S t A) :
    Approximates l Y A := by
  intro ε hε
  obtain ⟨v,hv,hv'⟩ := hy
  let δ := Real.sqrt ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨r,e,x,hx,he⟩ := finite_modes S hh ht y hd
  let f k := S.terminal (2*t) (x k)
  choose Z w hw hz using fun k => hm (e k) (x k) (hx k) (δ / (r+1)) (by positivity)
  refine ⟨r,Z,?_,hw⟩
  filter_upwards [hv,hv'.eventually_lt_const hd,
    (C.norm (y - ∑ k, f k)).eventually_lt_const he,eventually_all.mpr hz]
    with i hi h₁ h₂ h₃
  rw [volume_gap (w := fun k => w k i) hi (fun k => (h₃ k).1)]
  rw [map_sub,map_sum,← dist_eq_norm] at h₂
  have h₄ := sum_error (v := fun k => C.lift i (f k)) (w := fun k => w k i)
    hd (fun k => (h₃ k).2)
  have h₅ : dist (v i) (∑ k, w k i) < Real.sqrt ε := by
    refine (dist_triangle _ (C.lift i y) _).trans_lt ?_
    refine (add_le_add le_rfl (dist_triangle _ (∑ k, C.lift i (f k)) _)).trans_lt ?_
    exact (add_lt_add h₁ (add_lt_add h₂ h₄)).trans (by unfold δ; linarith only [Real.sqrt_pos.mpr hε])
  rw [dist_eq_norm] at h₅
  exact (pow_lt_pow_left₀ h₅ (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).trans_eq
    (Real.sq_sqrt hε.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
