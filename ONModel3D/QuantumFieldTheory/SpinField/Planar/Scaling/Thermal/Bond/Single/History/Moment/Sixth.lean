module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Grid

/-! # Sparse wall projections under a finite prediction record

We choose the moment after the spacing. The mixed powers are controlled
by first moments on the old walls. Only the last, bounded array is used
to select a single center.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open QFTInfra.LatticeMaximalCorrelation (shift)

open Displacement.Odd (width count cell)

variable {ι : Type} [Fintype ι] {c : ι → Site} {X : Observable}
variable {r s b d q : ℕ} {ρ K C A U δ : ℝ}

theorem WallGrid.next [Nonempty ι] (h : WallGrid ρ U q r s c X)
    (hX : Local r X) (hC : Costs b C A) (hr : b ≤ r)
    (hp : prediction X s ≤ K * ((r:ℝ)/s)^ρ) (ha : Allowance d q ρ C K U δ) :
    WallGrid ρ U q r (width d * s) (grow d s c) X := by
  let _ : Nonempty ↥(box d) := ⟨⟨0,Displacement.origin_mem _⟩⟩
  let R := 2*(width d*s)
  let x := fun i : ↥(box d) => cell s i.val
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) (hC.lower.trans (hr.trans h.radius))
  have hm := Nat.mul_le_mul_right s (Displacement.Odd.width_ge d)
  have hR : 2*(2*s) ≤ R := by unfold R; omega
  have hx (i : ↥(box d)) : x i ∈ box R :=
    Cut.box_subset (by unfold R; omega) (Displacement.Odd.cell_mem s i.property)
  have hd : Pairwise fun i j => 16*((2*s:ℕ):ℝ) < dist (x i) (x j) := fun _ _ hij =>
    Displacement.Odd.cell_separated hs (fun he => hij (Subtype.ext he))
  refine ⟨h.radius.trans (by omega), h.next_center d, fun w hw => ?_⟩
  let F (i : ↥(box d)) := normalized ρ r s c X (fun j => w (i,j))
  let Y (i) := wall (2*s) (F i)
  have hf (i) : Local s (F i) := source_local hX h.radius h.centers _ _
  have hy (i) : Local (2*s) (Y i) := ((hf i).mono (by omega)).wall (by omega)
  have hu (i) : normMoment (2*s) (q+1) (Y i) ≤ U := h.high _ (fun j => hw (i,j))
  have hv (i) : normMoment (2*s) 1 (Y i) ≤ C*K :=
    first hC hr h.radius hX hp h.centers (w := fun j => w (i,j)) (fun j => hw (i,j))
  rw [normalized_grow, wall_coeff, refine_wall hf hs, normMoment_smul,
    abs_of_pos (inv_pos.mpr (factor_pos d ρ)), inv_pow,
    inv_mul_le_iff₀ (pow_pos (factor_pos d ρ) _)]
  refine (project (by omega : 0 < R) (total_local hx hy).bounded q).trans ?_
  have eqn : (Fintype.card ↥(box d) : ℝ) = count d := by rw [Fintype.card_coe, count]
  have h₁ := branch hC ((hr.trans h.radius).trans (by omega)) hR hx hd hy hu hv ha.small
  rw [eqn] at h₁
  exact h₁.trans ha.contract

theorem wall_grid (hX : Local r X) (hC : Costs b C A) (hr : b ≤ r)
    (hk : ∀ σ, |X σ| ≤ K) (ha : Allowance d q ρ C K U δ) (n : ℕ)
    (hp : ∀ s : ℕ, r ≤ s → s ≤ width d ^ n * r → prediction X s ≤ K * ((r:ℝ)/s)^ρ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Site),
      WallGrid ρ U q r ((width d)^n*r) z X := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, WallGrid.beginning hX
      (by have := hC.lower; omega) hk ha.base ρ⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hp ⊢
    have hm := Nat.mul_le_mul_right (width d ^ n*r) (Displacement.Odd.width_ge d)
    have hu : width d ^ n*r ≤ width d*(width d ^ n*r) := by omega
    obtain ⟨I,hI,hn,z,h⟩ := ih fun s hs hs' => hp s hs (hs'.trans hu)
    exact ⟨↥(box d) × I, inferInstance, ⟨(⟨0,Displacement.origin_mem _⟩,Classical.arbitrary I)⟩, _,
      h.next hX hC hr (hp _ h.radius hu) ha⟩

theorem WallGrid.band (h : WallGrid ρ U q r s c X)
    (hX : Local r X) (hr : 0 < r) (hq : 12 ≤ q+1) :
    Band (2*s) (1+U) (fun i => (size ι ρ r s)⁻¹ • wall (2*s) (shift (c i) X)) := by
  have hs := h.radius
  have hl (i) := ((hX.translate (h.centers i)).mono (show r + (s-r) ≤ 2*s by omega))
  refine ⟨fun i => ((hl i).wall (by omega)).smul _,fun w hw => ?_⟩
  have he : (∑ i, w i • ((size ι ρ r s)⁻¹ • wall (2*s) (shift (c i) X))) =
      wall (2*s) (normalized ρ r s c X w) := by
    rw [normalized,wall_coeff,Displacement.Posterior.reading]
    have hh : wall (2*s) (∑ i, w i • shift (c i) X) =
        ∑ i, w i • wall (2*s) (shift (c i) X) := by
      funext σ
      rw [wall_linear _ (fun i => (hl i).bounded)]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hh,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he]
  exact (twelve (((source_local hX hs h.centers ρ w).mono
    (show s ≤ 2*s by omega)).wall (by omega)) hq).trans (add_le_add_right (h.high w hw) _)

theorem WallGrid.select [Nonempty ι] (h : WallGrid ρ U q r s c X)
    (hX : Local r X) (hC : Costs b C A) (hr : b ≤ r) (hq : 12 ≤ q+1) :
    normMoment (2 * reach (2*s)) 6 (wall (2 * reach (2*s)) X) ≤
      C * (spending C A (1+U) 10 * ((r:ℝ)/s)^ρ)^6 := by
  have hr' : 0 < r := by have := hC.lower; omega
  have hs := h.radius
  have ht : b ≤ 2*s := by omega
  have h₀ := size_pos (ι := ι) ρ hr' (hr'.trans_le hs)
  obtain ⟨a,ha,hb,hh⟩ := (h.band hX hr' hq).iterate hC ht 10 le_rfl
  obtain ⟨i,hi⟩ := Displacement.Posterior.choose hb
  have hu₀ := reach_le (2*s)
  have hx : c i ∈ box (reach (2*s)) := Cut.box_subset (by omega) (h.centers i)
  have hl : Local (reach (2*s)) (shift (c i) X) :=
    (hX.translate (h.centers i)).mono (by omega)
  have hu : level (reach (2*s)) 12 (a i) (wall (reach (2*s))
      ((size ι ρ r s)⁻¹ • wall (2*s) (shift (c i) X))) ≤ 1 := hh i
  have he : wall (reach (2*s)) (wall (2*s) (shift (c i) X)) =
      wall (reach (2*s)) (shift (c i) X) :=
    gibbsAverage_tower (Cut.box_subset (Nat.sub_le_sub_right hu₀ 1)) hl.bounded
  rw [wall_coeff, he] at hu
  have h₁ := level_le (ha i) hu
  rw [normMoment_smul, abs_of_pos (inv_pos.mpr h₀), inv_pow,
    inv_mul_le_iff₀ (pow_pos h₀ _), ← mul_pow] at h₁
  have h₂ : size ι ρ r s * a i ≤ spending C A (1+U) 10 * ((r:ℝ)/s)^ρ := by
    rw [size, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  refine (hC.recenter (ht.trans hu₀) hx hX.bounded hl).trans ?_
  exact mul_le_mul_of_nonneg_left (h₁.trans
    (pow_le_pow_left₀ (mul_pos h₀ (ha i)).le h₂ 6)) hC.pos.le

theorem sixth_uniform (hC : Costs b C A) (hρ : ρ < 3) (hk : 0 < K) :
    ∃ (d : ℕ) (L : ℝ), 0 < L ∧ ∀ (r n : ℕ), b ≤ r → ∀ X : Observable,
      Local r X → (∀ σ, |X σ| ≤ K) →
      (∀ s : ℕ, r ≤ s → s ≤ width d ^ n * r → prediction X s ≤ K * ((r:ℝ)/s)^ρ) →
      let s := width d ^ n * r
      normMoment (2 * reach (2*s)) 6 (wall (2 * reach (2*s)) X) ≤
        C * (L * ((r:ℝ)/s)^ρ)^6 := by
  obtain ⟨d,q,U,δ,ha⟩ := allowance hC.pos hρ hk
  have hu : 0 ≤ U := (pow_pos hk _).le.trans ha.base
  refine ⟨d,spending C A (1+U) 10,spending_pos hC.pos hC.exterior_pos (by positivity) _,?_⟩
  intro r n hr X hX hx hp
  obtain ⟨I,hI,hn,c,h⟩ := wall_grid hX hC hr hx ha n hp
  exact h.select hX hC hr ha.order

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
