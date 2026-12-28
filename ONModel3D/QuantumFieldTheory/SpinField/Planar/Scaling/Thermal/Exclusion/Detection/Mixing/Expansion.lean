module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Clamp

/-! A common radial expansion for a moving subreading and the
original point source. The origin of the dyadic grid can be placed
beyond a fixed number of steps. Coefficients are obtained from the
simple bottom and then clipped on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory Selection.Threshold
open Wall (Observable)
open scoped Topology

variable {P : Fiber} {χ : P.Charge} {α : ℝ}
variable {ι : Type*} {l : Filter ι} {X W : ι → Observable} {r : ι → ℕ}
    {J : ℕ} {U V : ℝ}

/-- Simplicity is required only in the one charge containing the source. -/
def SimpleBottom (P : Fiber) (χ : P.Charge) : Prop :=
  ∀ v ∈ level P.heat (P.bottom χ), P.project χ v = v → ∃ b : ℝ, v = b • P.ground χ

/-- At the first large mirror the charge expansion has bounded norm.
At later doublings the same vector is evolved radially, then read by
a contraction. The point source occupies only the ground level. -/
def Expansion (P : Fiber) (χ : P.Charge) (l : Filter ι) (X W : ι → Observable)
    (r : ι → ℕ) (J : ℕ) (U : ℝ) : Prop :=
  ∃ (x : Component P χ) (A : ℝ), A ≠ 0 ∧ ‖x.state 0‖ ≤ U ∧
    ∀ k : ℕ, ∃ T : P.E →L[ℝ] P.E, (∀ v, ‖T v‖ ≤ ‖v‖) ∧ ∀ c : ℝ,
      Tendsto (fun i => valueAt (X i) (W i) c (r i) (J+k)) l
        (𝓝 ‖T (x.state k - multiplier k (P.bottom χ) • ((c * A) • P.ground χ))‖)

theorem cancellation (h : SimpleBottom P χ) (hg : Gap P χ α)
    (he : Expansion P χ l X W r J U) :
    ∃ c : ℝ, ∀ k : ℕ, ∃ a ≤ multiplier k α * U,
      Tendsto (fun i => valueAt (X i) (W i) c (r i) (J+k)) l (𝓝 a) := by
  obtain ⟨x,A,hA,hx,ht⟩ := he
  obtain ⟨b,hb⟩ := h _ (x.eigen _) (x.own _)
  refine ⟨b/A,fun k => ?_⟩
  obtain ⟨T,hT,hl⟩ := ht k
  refine ⟨_,?_,hl (b/A)⟩
  rw [div_mul_cancel₀ _ hA,← hb]
  exact (hT _).trans ((x.tail hg k).trans
    (mul_le_mul_of_nonneg_left hx (multiplier_pos ..).le))

theorem factor_mul (J k : ℕ) (α : ℝ) :
    (2 * factor (J+k))^α * multiplier k α = (2 * factor J)^α := by
  have h : 2 * factor (J+k) = 2 * factor J * (2:ℝ)^k := by
    unfold factor
    rw [pow_add]
    ring
  have hJ := factor_pos J
  rw [h,Real.mul_rpow (by positivity) (by positivity),multiplier,Real.rpow_neg (by positivity),
    mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem Expansion.long (he : Expansion P χ l X W r J U)
    (h : SimpleBottom P χ) (hg : Gap P χ α)
    (hw : ∀ i, Portion (X i) (r i) (W i)) (hV : U < V) :
    ∃ c ∈ Set.Icc (0:ℝ) 1, ∀ k : ℕ, ∀ᶠ i in l,
      (2 * factor (J+k))^α * valueAt (X i) (W i) c (r i) (J+k) ≤
        (2 * factor J)^α * V := by
  obtain ⟨c,hc⟩ := cancellation h hg he
  refine ⟨clip c,clip_mem c,fun k => ?_⟩
  obtain ⟨a,ha,hl⟩ := hc k
  have ha' := ha.trans_lt (mul_lt_mul_of_pos_left hV (multiplier_pos k α))
  filter_upwards [hl.eventually_le_const ha'] with i hi
  have hn := factor_pos (J+k)
  exact (mul_le_mul_of_nonneg_left (((hw i).clip_le c (J+k)).trans hi)
    (by positivity : 0 ≤ (2 * factor (J+k))^α)).trans_eq
      (by rw [← mul_assoc,factor_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
