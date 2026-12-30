module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The comparison of two sets separated by a gap comparable to the size
of the smaller one has fixed moments bounded uniformly in the scale, for
every lattice box with the true spins outside. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open LayerBridge.Exterior (read)
open Chain.Scale.Report.Gain.Carrier (cuboid mixed)
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem apart_gap {A C : Finset Site} {z : Site} {R : ℕ} (hA : A ⊆ move z (box R))
    (hC : Disjoint C (move z (box (R+1)))) : Apart A C := by
  have key {x y : Site} (hx : x ∈ A) (hy : y ∈ C) (h : ∀ i, |y i - x i| ≤ 1) : False := by
    refine disjoint_left.mp hC hy (mem_cube_iff.mpr fun i => ?_)
    have h₁ := mem_cube_iff.mp (hA hx) i
    have h₂ := abs_le.mp (h i)
    push_cast
    omega
  refine disjoint_left.mpr fun e hi ho => ?_
  have ht (i : Fin 3) : e.1 i ≤ target e i ∧ target e i ≤ e.1 i + 1 := by
    by_cases hi : i = e.2 <;> simp [target,hi]
  rcases mem_incident.mp hi with h | h <;> rcases mem_incident.mp ho with h' | h'
  · exact key h h' fun i => by simp
  · exact key h h' fun i => by have := ht i; rw [abs_le]; omega
  · exact key h h' fun i => by have := ht i; rw [abs_le]; omega
  · exact key h h' fun i => by simp

private theorem weight_bounds (V : Finset Site) (σ : Ω) (η : Pattern 2 V) :
    Real.exp (-(betaChi * (incidentBonds V).card)) ≤ weight betaChi V (fun x => (σ x).val) η ∧
      weight betaChi V (fun x => (σ x).val) η ≤ Real.exp (betaChi * (incidentBonds V).card) := by
  have hβ := Threshold.betaChi_pos.le
  have hs : |∑ e ∈ incidentBonds V, ⟪(fillRegion V σ η e.1).val,(fillRegion V σ η (target e)).val⟫_ℝ| ≤
      (incidentBonds V).card := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) fun e _ => ?_).trans_eq (by simp))
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,mul_one]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  rw [weight_fill]
  constructor <;> refine Real.exp_le_exp.mpr ?_
  · rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left h₁ hβ
  · exact mul_le_mul_of_nonneg_left h₂ hβ

/-- Finite energy of a conditional density. -/
theorem log_cond_le {V U : Finset Site} (h : U ⊆ V) (σ : Ω) :
    |Real.log (cond V U σ)| ≤ 2 * (betaChi * (incidentBonds U).card) := by
  let m := betaChi * (incidentBonds U).card
  have hp (τ : Ω) : Real.exp (-(2*m)) ≤ conditionalDensity betaChi U τ (read U σ) ∧
      conditionalDensity betaChi U τ (read U σ) ≤ Real.exp (2*m) := by
    let Z := ∫ ξ, weight betaChi U (fun x => (τ x).val) ξ ∂reference 2 U
    have hw := integrable_weight (N := 2) betaChi U fun x => (τ x).val
    have h₁ : Real.exp (-m) ≤ Z := by
      refine (le_of_eq (by simp)).trans (integral_mono (integrable_const (Real.exp (-m))) hw fun ξ => (weight_bounds U τ ξ).1)
    have h₂ : Z ≤ Real.exp m :=
      (integral_mono hw (integrable_const (Real.exp m)) fun ξ => (weight_bounds U τ ξ).2).trans_eq (by simp)
    have hZ : 0 < Z := partition_pos betaChi U _
    obtain ⟨a₁,a₂⟩ := weight_bounds U τ (read U σ)
    rw [show -(2*m) = -m-m by ring,show 2*m = m-(-m) by ring,Real.exp_sub,Real.exp_sub]
    exact ⟨div_le_div₀ (Real.exp_pos _).le a₁ hZ h₂ |>.trans_eq rfl,
      div_le_div₀ (Real.exp_pos _).le a₂ (Real.exp_pos _) h₁⟩
  have hc : Continuous fun τ : Ω => conditionalDensity betaChi U τ (read U σ) :=
    (continuous_conditionalDensity 2 U).comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hi : Integrable (fun τ : Ω => conditionalDensity betaChi U τ (read U σ)) (updateLaw betaChi V σ).toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hl : Real.exp (-(2*m)) ≤ cond V U σ := by
    rw [cond_eq h,windowDensity_apply]
    exact (le_of_eq (by simp)).trans (integral_mono (integrable_const (Real.exp (-(2*m)))) hi fun τ => (hp τ).1)
  have hu : cond V U σ ≤ Real.exp (2*m) := by
    rw [cond_eq h,windowDensity_apply]
    exact (integral_mono hi (integrable_const (Real.exp (2*m))) fun τ => (hp τ).2).trans_eq (by simp)
  exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (cond_pos ..)).mpr hl,(Real.log_le_iff_le_exp (cond_pos ..)).mpr hu⟩

private theorem small_gap {N : ℕ} (k : ℕ) {B A C : Finset Site} {z : Site} (hA : A ⊆ B) (hC : C ⊆ B)
    (hA' : A ⊆ move z (box N)) (hd : Disjoint A C) (h : Apart A C) (ν : ProbabilityMeasure Ω) :
    (∫ σ, |mixed B A C σ|^k ∂ν.toMeasure) ≤ (4 * (betaChi * (6 * (2*N+1)^3)))^k := by
  have hβ := Threshold.betaChi_pos.le
  have hc : ((incidentBonds A).card:ℝ) ≤ 6 * (2*N+1)^3 := by
    have h₁ : (incidentBonds A).card ≤ A.card*3 + A.card*3 := by
      refine (card_union_le _ _).trans (add_le_add ?_ (card_image_le.trans ?_)) <;>
        rw [card_product,card_univ,Fintype.card_fin]
    have h₂ : A.card ≤ (2*N+1)^3 := (card_le_card hA').trans_eq ((card_map _).trans (box_card N))
    have h₃ : (incidentBonds A).card ≤ 6 * (2*N+1)^3 := by omega
    exact_mod_cast h₃
  have hb (σ : Ω) : |mixed B A C σ| ≤ 4 * (betaChi * (6 * (2*N+1)^3)) := by
    rw [mixed_eq hA hC h]
    have h₁ := log_cond_le (subset_sdiff.mpr ⟨hA,hd⟩ : A ⊆ B \ C) σ
    have h₂ := log_cond_le hA σ
    have h₃ := mul_le_mul_of_nonneg_left hc hβ
    refine (abs_sub _ _).trans ?_
    linarith only [h₁,h₂,h₃]
  refine (integral_mono_of_nonneg (.of_forall fun σ => pow_nonneg (abs_nonneg _) k) (integrable_const _)
    (.of_forall fun σ => pow_le_pow_left₀ (abs_nonneg _) (hb σ) k)).trans_eq (by simp)

private theorem separate_shells {k l : ℕ} {u v : Site} (hu : u ∈ cubeWall k) (hv : v ∈ cubeWall l)
    (h : k + 22 ≤ l) : 64 < ‖3 • u - 3 • v‖ := by
  obtain ⟨hv₁,hv₂⟩ := mem_shell.mp hv
  have hn (n : ℕ) (hn : n = 64) : 3 • u - 3 • v ∉ box n := by
    intro hh
    refine hv₂ (mem_box_iff.mpr fun i => ?_)
    have h₁ := mem_box_iff.mp hh i
    have h₂ := mem_box_iff.mp (mem_shell.mp hu).1 i
    have h₃ : (3 • u - 3 • v) i = 3 * u i - 3 * v i := by
      change 3 • u i - 3 • v i = _
      simp only [nsmul_eq_mul]
      rfl
    rw [h₃] at h₁
    omega
  have hh := hn 64 rfl
  rw [Critical.mem_box_norm] at hh
  exact_mod_cast not_le.mp hh

/-- Information across a gap of comparable width, with true spins on all
faces of the box. The constant depends on the ratio and the power only. -/
theorem moment (hν : IsFreeBoundaryState betaChi ν) (K k : ℕ) :
    ∃ C₀ : ℝ, ∀ (a b z : Site) (A C : Finset Site) (R r : ℕ), 1 ≤ r → R ≤ K * r →
      A ⊆ cuboid a b → C ⊆ cuboid a b → A ⊆ move z (box R) → Disjoint C (move z (box (R+r))) →
      (∫ σ, |mixed (cuboid a b) A C σ|^k ∂ν.toMeasure) ≤ C₀ := by
  obtain ⟨D,hD,h⟩ := surprise_product hν
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp h
  let q := 9 + 132 * k
  let κ := K * q + 3 + 44 * k
  let M' := (2*κ+1)^3
  let r₀ := q * (2*L₀+2)
  let I := Fin (2*k) × Option (Fin M' × Bool)
  let E : ℝ := k.factorial + ((Fintype.card I + 1:ℝ)^(2*k) *
    (1 + Fintype.card I * ((2*k).factorial * 2)) + M'^(2*k) * D^(2*k))
  refine ⟨max E ((4 * (betaChi * (6 * (2*(K*r₀ : ℕ)+1)^3)))^k),?_⟩
  intro a b z A C R r hr hR hA hC hA' hC'
  have grow {m n : ℕ} (h : m ≤ n) : move z (box m) ⊆ move z (box n) :=
    map_subset_map.mpr (Critical.Cut.box_subset h)
  have hap : Apart A C := apart_gap hA' (hC'.mono_right (grow (by omega)))
  have hd : Disjoint A C := (hC'.mono_right (hA'.trans (grow (by omega)))).symm
  rcases lt_or_ge r r₀ with hs | hs
  · refine (small_gap k hA hC (hA'.trans (grow (hR.trans (Nat.mul_le_mul_left K hs.le)))) hd hap ν).trans
      (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  let L := (r/q-1)/2
  have hq : 0 < q := by omega
  have hdiv : 2*L₀+2 ≤ r/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hs)
  have hL : L₀ ≤ L := by omega
  have hw : width L ≤ r/q := by unfold width; omega
  have hw' : r/q ≤ width L + 1 := by unfold width; omega
  have hw₁ : 1 ≤ width L := by unfold width; omega
  have hrq : q * width L ≤ r := (Nat.mul_le_mul_left q hw).trans (Nat.mul_div_le r q)
  have hrq' : r ≤ q * (3 * width L) := by
    have h₁ := Nat.lt_mul_div_succ r hq
    exact h₁.le.trans (Nat.mul_le_mul_left q (by omega))
  let k₀ := (R+4*width L)/(3*width L)+1
  let l (s : Fin (2*k)) := k₀ + 22 * s.val
  have h₃ : 0 < 3 * width L := by omega
  have hk₁ : R + 4*width L < 3*width L*k₀ := Nat.lt_mul_div_succ _ h₃
  have hk₂ : 3*width L*k₀ ≤ R + 7*width L := by
    have := Nat.mul_div_le (R+4*width L) (3*width L)
    rw [show 3*width L*k₀ = 3*width L*((R+4*width L)/(3*width L)) + 3*width L by unfold k₀; ring]
    omega
  have hk₃ : k₀ ≤ K*q+3 := by
    have h₄ : R + 4*width L < (K*q+2) * (3*width L) := by
      have := hR.trans (Nat.mul_le_mul_left K hrq')
      have e : (K*q+2)*(3*width L) = K*(q*(3*width L)) + 6*width L := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul h₃).mpr h₄
    omega
  have hl (s : Fin (2*k)) : 1 ≤ l s ∧ l s ≤ κ ∧ R + 4*width L < 3*width L*l s ∧ 3*width L*l s + (3*L+1) ≤ R+r := by
    have hsk := s.isLt
    refine ⟨show 1 ≤ k₀ + 22 * s.val from (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _),
      show k₀ + 22 * s.val ≤ K * q + 3 + 44 * k by omega,hk₁.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),?_⟩
    have e : 3*width L*l s = 3*width L*k₀ + 66*(width L*s.val) := by unfold l; ring
    have h₄ : width L*s.val ≤ width L*(2*k) := Nat.mul_le_mul_left _ hsk.le
    have e' : q*width L = 9*width L + 66*(width L*(2*k)) := by unfold q; ring
    have h₅ : 3*L+1 ≤ 2*width L := by unfold width; omega
    omega
  choose M c U hM hM' hc _ hwall using fun s => shell_wall (hl s).1 hA hC hA' hC' (hl s).2.2.1 (hl s).2.2.2
  have hMM (s) : M s ≤ M' := (hM' s).trans (Nat.pow_le_pow_left (by have := (hl s).2.1; omega) 3)
  let o (s : Fin (2*k)) (j : ℕ) := center z L (3 • c s j)
  let B := cuboid a b
  let r' (i : I) := error B A C L (M i.1) (o i.1) (U i.1) (i.2.map fun p => (p.1.val,p.2))
  have hsep (s t : Fin (2*k)) (hst : s ≠ t) (i j : ℕ) (hi : i < M s) (hj : j < M t) :
      64 < ‖3 • c s i - 3 • c t j‖ := by
    rcases lt_or_gt_of_ne (fun he => hst (Fin.ext he) : s.val ≠ t.val) with h | h
    · exact separate_shells (hc s i hi) (hc t j hj) (by unfold l; omega)
    · rw [norm_sub_rev]
      exact separate_shells (hc t j hj) (hc s i hi) (by unfold l; omega)
  refine moment_of_walls (κ := ℕ) (I := I) (M := M') hD (T := fun s => range (M s))
    (S := fun s j σ => surprise (o s j) L (rest B (U s) j) (U s j) σ + 1) (r := r')
    (fun s => nonempty_range_iff.mpr (hM s).ne') (fun s => (card_range _).trans_le (hMM s))
    (fun s j σ => le_add_of_nonneg_left (le_max_right _ _)) (fun i hi => ⟨?_,?_⟩) (fun i σ => error_pos _ σ)
    (fun i => (hwall i.1).error_mean hν hA hd _) (fun s σ => ?_) (mixed_negative hν hA hC hd hap)
  · exact (continuous_finsetProd _ fun s _ => (continuous_surprise _ _ _ _).add continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · have hi' (s) := mem_range.mp (hi s)
    exact hL₀ L hL z (fun s => 3 • c s (i s)) (fun s => rest B (U s) (i s)) (fun s => U s (i s))
      (fun s t hst => hsep s t hst _ _ (hi' s) (hi' t)) (fun s => (hwall s).rect _ (hi' s))
      (fun s => (hwall s).fresh _ (hi' s)) fun s => (hwall s).small _ (hi' s)
  · refine ((hwall s).upper hA hC hap (hMM s) σ).trans (add_le_add ?_ ?_)
    · exact sum_le_sum fun j _ => le_add_of_nonneg_right zero_le_one
    · rw [Fintype.sum_prod_type]
      exact single_le_sum (f := fun s => ∑ i, max (Real.log (r' (s,i) σ)) 0)
        (fun s _ => sum_nonneg fun i _ => le_max_right _ _) (mem_univ s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
