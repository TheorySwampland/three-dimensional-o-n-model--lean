module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Room
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The bound of outer words in the magnetic unit of a realization. For outer
points at a fixed mutual distance the constant depends only on this
distance and on the number of points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open QFTInfra.Foundation
open Stress (position)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open StatisticalMechanics.Stiffness.Geometry (mem_move_box)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {n : ℕ} {ρ : ℝ}

/-- The points have the given distance from the origin and from each other. -/
def Apart (ρ : ℝ) (y : Config 2 n) : Prop :=
  (∀ i, 4*ρ ≤ ‖y i‖) ∧ ∀ i j, i ≠ j → 4*ρ ≤ ‖y i - y j‖

private theorem lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > (0:ℝ), ∀ i, r ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1,one_pos,fun i => (h.false i).elim⟩
  · obtain ⟨i,hi⟩ := Finite.exists_min f
    exact ⟨f i,hf i,hi⟩

theorem room_apart (m n : ℕ) : ∃ ρ > (0:ℝ), ρ ≤ 1 ∧ ∀ y ∈ room m n, ∀ v : Config 2 n,
    dist v y < ρ → Apart ρ v := by
  have hf (p : Fin n) : ∃ ρ > (0:ℝ), ∀ y ∈ room m n, ρ ≤ ‖y p‖ := by
    rcases (room m n).eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,fun y hy => by simp [he] at hy⟩
    obtain ⟨y,hy,hm⟩ := (room_compact m n).exists_isMinOn hne
      (continuous_apply p).norm.continuousOn
    refine ⟨‖y p‖,norm_pos_iff.mpr fun hz => ?_,fun v hv => hm hv⟩
    exact Fin.succ_ne_zero p (room_distinct hy (by simp [hz] :
      (Fin.cons (0:Point 2) y : Config 2 (n+1)) p.succ = (Fin.cons (0:Point 2) y : Config 2
          (n+1)) 0))
  have hg (p : Fin n × Fin n) : ∃ ρ > (0:ℝ), p.1 ≠ p.2 → ∀ y ∈ room m n, ρ ≤ ‖y p.1 - y p.2‖ := by
    rcases (room m n).eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,fun _ y hy => by simp [he] at hy⟩
    obtain ⟨y,hy,hm⟩ := (room_compact m n).exists_isMinOn hne
      ((continuous_apply p.1).sub (continuous_apply p.2)).norm.continuousOn
    by_cases hp : p.1 = p.2
    · exact ⟨1,one_pos,fun h => (h hp).elim⟩
    refine ⟨‖y p.1 - y p.2‖,norm_pos_iff.mpr fun hz => ?_,fun _ v hv => hm hv⟩
    refine hp (Fin.succ_injective _ (room_distinct hy ?_))
    simpa using sub_eq_zero.mp hz
  choose f hf hf' using hf
  choose g hg hg' using hg
  obtain ⟨r,hr,hr'⟩ := lower f hf
  obtain ⟨s,hs,hs'⟩ := lower g hg
  refine ⟨min 1 (min r s / 8),by positivity,min_le_left _ _,fun y hy v hv => ?_⟩
  have h₀ : min 1 (min r s / 8) ≤ min r s / 8 := min_le_right _ _
  have h₁ := h₀.trans (div_le_div_of_nonneg_right (min_le_left r s) (by norm_num))
  have h₂ := h₀.trans (div_le_div_of_nonneg_right (min_le_right r s) (by norm_num))
  have hd (i) : ‖v i - y i‖ < min 1 (min r s / 8) := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist v y i).trans_lt hv
  constructor
  · intro i
    have h := (hr' i).trans (hf' i y hy)
    have ht := norm_sub_norm_le (y i) (y i - v i)
    rw [sub_sub_cancel,norm_sub_rev] at ht
    linarith [hd i]
  · intro i j hij
    have h := (hs' (i,j)).trans (hg' (i,j) hij y hy)
    have he : y i - y j = (v i - v j) - (v i - y i) + (v j - y j) := by abel
    have ht : ‖y i - y j‖ ≤ ‖v i - v j‖ + ‖v i - y i‖ + ‖v j - y j‖ := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith [hd i,hd j]

private theorem coordinate {a : Spacing} {x y : Site} {t : ℝ}
    (h : t ≤ ‖position a x - position a y‖) (ht : 0 < t) : ∃ i,
        t ≤ a.val * |((x i - y i : ℤ) : ℝ)| := by
  by_contra! hc
  refine h.not_gt ((pi_norm_lt_iff ht).mpr fun i => ?_)
  have := hc i
  change ‖a.val * (x i : ℝ) - a.val * (y i : ℝ)‖ < t
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos a.property]
  exact_mod_cast this

private theorem far {a : Spacing} {x y : Site} {d e : ℕ}
    (h : 4*ρ ≤ ‖position a x - position a y‖) (hρ : 0 < ρ)
    (hd : a.val * d ≤ ρ) (he : a.val * e ≤ ρ) (ha : a.val ≤ ρ) :
    Disjoint (move x (box d)) (move y (box (e+1))) := by
  obtain ⟨i,hi⟩ := coordinate h (by positivity)
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  have h₁ := (mem_move_box.mp hv) i
  have h₂ := (mem_move_box.mp hw) i
  have h₃ : |x i - y i| ≤ (d:ℤ) + (e+1 : ℕ) := by
    have : x i - y i = (v i - y i) - (v i - x i) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have h₄ : |((x i - y i : ℤ) : ℝ)| ≤ (d:ℝ) + ((e:ℝ)+1) := by exact_mod_cast h₃
  have h₅ := mul_le_mul_of_nonneg_left h₄ a.property.le
  nlinarith only [hi,h₅,hd,he,ha,hρ]

private theorem neighbor (y : Site) (d : ℕ) :
    neighborhood (move y (box d)) ⊆ move y (box (d+1)) :=
  (XY.Current.Packing.neighborhood_move_subset y (box d)).trans
    (Finset.map_subset_map.mpr (Critical.Activation.neighborhood_box _))

variable {S : LatticeFamily} {η c C : ℝ}

theorem entry_bound (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (Q : FieldLaw 2) (b : ℕ → Length.Band) (a z : ℕ → Spacing), Realization S b a z Q →
      ∀ᶠ k in atTop, ∀ (n : ℕ) (l : Fin n → Fin 2) (w : Fin n → Site),
        Apart ρ (position (a k) ∘ w) → ∀ (L : ℕ), (a k).val * L ≤ ρ →
        ∀ W : Ω → ℝ, Continuous W → DependsOn W (box L : Set Site) →
          |entry (b k) (z k) W l w| ≤
            B^n * ∫ σ, |Contact.project (b k) (box L) W σ| ∂(XY.freeState (b k)).toMeasure := by
  obtain ⟨K,hK,ho⟩ := outer_bound
  obtain ⟨N,_,D,hN,_,hD,hax⟩ := hg.axial_bounds hη hc hC
  let M := D * (2/ρ)^(3/2:ℝ) * 2
  refine ⟨K * Real.sqrt M,by positivity,?_⟩
  intro Q b a z h
  have hd : Tendsto (fun k => (a k).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.fine,Eventually.of_forall fun k => (a k).property⟩)
  have hm := (h.mass.const_mul 8)
  rw [mul_zero] at hm
  filter_upwards [hd.eventually_ge_atTop ((N+2:ℕ)/ρ),hm.eventually_le_const one_pos,
    h.unit.eventually_le_const one_lt_two,
    Tendsto.eventually_le_const zero_lt_one h.fine] with k hk hmk huk ha₁
  intro n l w hw L hL W hW hWd
  have ha : 0 < (a k).val := (a k).property
  let d := ⌊ρ * (a k).val⁻¹⌋₊
  have hr : ((N+2:ℕ):ℝ) ≤ ρ * (a k).val⁻¹ := by
    rwa [div_le_iff₀ hρ,mul_comm] at hk
  have hdN : N+2 ≤ d := Nat.le_floor hr
  have hdu : (d:ℝ) ≤ ρ * (a k).val⁻¹ := Nat.floor_le (by positivity)
  have hdl : ρ * (a k).val⁻¹ < d+1 := Nat.lt_floor_add_one _
  have hda : (a k).val * d ≤ ρ := by
    refine (mul_le_mul_of_nonneg_left hdu ha.le).trans_eq ?_
    rw [mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one]
  have haρ : (a k).val ≤ ρ := by
    have : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (by omega)
    nlinarith only [hda,this,ha]
  have hmb := m_nonneg (Length.in_band (b k).property)
  have hdm : (8:ℝ) * d * m (b k) ≤ 1 := by
    refine le_trans ?_ hmk
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hmb) (by norm_num)
    exact hdu.trans (mul_le_of_le_one_left (inv_nonneg.mpr ha.le) hρ')
  let R₀ := meshRadius (a k)
  have hR₀ : (R₀:ℝ) ≤ (a k).val⁻¹ := by
    change ((meshRadius (a k) : ℕ) : ℝ) ≤ _
    rw [meshRadius_eq_floor ha₁]
    exact Nat.floor_le (inv_nonneg.mpr ha.le)
  have hdR : d ≤ R₀ := by
    change _ ≤ meshRadius (a k)
    rw [meshRadius_eq_floor ha₁]
    exact Nat.floor_mono (mul_le_of_le_one_left (inv_nonneg.mpr ha.le) hρ')
  have hRm : (R₀:ℝ) * m (b k) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hR₀ hmb).trans ?_
    have := mul_nonneg (inv_nonneg.mpr ha.le) hmb
    linarith only [hmk,this]
  have hd₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hquot : (R₀:ℝ)/d ≤ 2/ρ := by
    rw [div_le_div_iff₀ hd₀ hρ]
    have h₂ : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have h₃ := mul_le_mul_of_nonneg_right hR₀ hρ.le
    linarith only [h₃,hdl,h₂]
  have hquot₁ : 1 ≤ (R₀:ℝ)/d := (one_le_div hd₀).mpr (Nat.cast_le.mpr hdR)
  have hax' := (hax (b k) (b k).property d R₀ (by omega) hdR hRm).2
  have hA : 0 ≤ axial (XY.freeState (b k)) R₀ :=
    (free_regular (Length.in_band (b k).property)).axial_nonneg _
  have hp : ((R₀:ℝ)/d)^(3/2-η) ≤ (2/ρ)^(3/2:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hquot₁ (by linarith : 3/2-η ≤ 3/2)).trans
      (Real.rpow_le_rpow (by positivity) hquot (by norm_num))
  have hz : (z k).val^2 * axial (XY.freeState (b k)) d ≤ M := by
    refine (mul_le_mul_of_nonneg_left (hax'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp hD.le) hA)) (sq_nonneg _)).trans ?_
    unfold M
    have := mul_le_mul_of_nonneg_left huk (by positivity : 0 ≤ D * (2/ρ)^(3/2:ℝ))
    linarith only [this]
  have hleg : (z k).val * leg (XY.freeState (b k)) d ≤ Real.sqrt M := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    change (z k).val^2 * Real.sqrt (axial (XY.freeState (b k)) d)^2 ≤ M
    rwa [Real.sq_sqrt ((free_regular (Length.in_band (b k).property)).axial_nonneg _)]
  have hzero (i) : 4*ρ ≤ ‖position (a k) (w i) - position (a k) 0‖ := by
    have he : position (a k) 0 = 0 := by ext j; simp [position]
    rw [he,sub_zero]
    exact hw.1 i
  have hbox : box (L+1) = move 0 (box (L+1)) := by
    ext x
    simpa using (mem_move (Λ := box (L+1)) 0 x).symm
  have hD₁ (i) : Disjoint (move (w i) (box d)) (box (L+1)) := by
    rw [hbox]
    exact far (hzero i) hρ hda hL haρ
  have hself (i) : w i ∉ box L := fun hi =>
    Finset.disjoint_left.mp (hD₁ i) (mem_move_box.mpr fun j => by simp)
      (Critical.Cut.box_subset (Nat.le_succ L) hi)
  unfold entry
  rw [project_word (b k) (box L) hW l w hself,abs_mul,abs_of_pos (pow_pos (z k).property n)]
  have hmain := ho (b k) d (by omega) hdm n l w (box (L+1)) _
    (Contact.project_continuous (b k) (box L) hW)
    ((Contact.project_depends (b k) (box L) hW hWd).mono (Finset.coe_subset.mpr
      (Critical.Activation.neighborhood_box _))) hD₁ fun i j hij =>
        (far (hw.2 i j hij) hρ hda hda haρ).mono_right (neighbor _ _)
  refine (mul_le_mul_of_nonneg_left hmain (pow_nonneg (z k).property.le n)).trans ?_
  rw [← mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ n)
    (integral_nonneg fun _ => abs_nonneg _)
  · exact mul_nonneg (z k).property.le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hleg (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
