module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moments of the information between two sets across a gap comparable
to the smaller one, when the spins on finitely many rectangles are known.
The k-th moment grows at most like a fixed power of k to the k. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private theorem separate_shells {k l : ℕ} {u v : Site} (hu : u ∈ cubeWall k) (hv : v ∈ cubeWall l)
    (h : k + 22 ≤ l) : 64 < ‖3 • u - 3 • v‖ := by
  have hn (n : ℕ) (hn : n = 64) : 3 • u - 3 • v ∉ box n := by
    intro hh
    refine (mem_shell.mp hv).2 (mem_box_iff.mpr fun i => ?_)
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

/-- The constant B depends on the ratio only. -/
theorem info_moment (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → ∀ (z : Site) (J A C : Finset Site) (R r : ℕ), 1 ≤ r → R ≤ K*r →
      (∃ Q : Finset (Site × Site), Q.card ≤ 200 ∧ J = Q.biUnion Layer.rect) → A ⊆ move z (box R) →
      Disjoint C (move z (box (R+r))) → Disjoint J A →
      (∫ σ, |info ν J C A σ|^k ∂ν.toMeasure) ≤ ((B*k : ℕ):ℝ)^(B*k) := by
  obtain ⟨D,hD,h⟩ := surprise_product hν
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp h
  obtain ⟨d,hd⟩ := exists_nat_ge D
  obtain ⟨e,he⟩ := exists_nat_ge (4 * (betaChi * 6))
  let a := 282*K+95
  let c' := 282*K*(2*L₀+2)+1
  let b := 7*a+d+e+c'+17
  refine ⟨b,by omega,?_⟩
  intro k hk z J A C R r hr hR hJ hA hC hJA
  let q := 9 + 132 * k
  let κ := K * q + 3 + 44 * k
  let M' := (2*κ+1)^3
  let r₀ := q * (2*L₀+2)
  let I := Fin (2*k) × Option (Fin M' × Bool)
  have grow {m n : ℕ} (h : m ≤ n) : move z (box m) ⊆ move z (box n) :=
    map_subset_map.mpr (Critical.Cut.box_subset h)
  have hdA : Disjoint (J ∪ C) A := disjoint_union_left.mpr
    ⟨hJA,hC.mono_right (hA.trans (grow (by omega)))⟩
  have hbk : (1:ℝ) ≤ ((b*k : ℕ):ℝ) := by
    have : 1 ≤ b*k := Nat.mul_pos (by omega) hk
    exact_mod_cast this
  have hq141 : q ≤ 141*k := by omega
  have final : ((b*k : ℕ):ℝ)^(17*k) ≤ ((b*k : ℕ):ℝ)^(b*k) :=
    pow_le_pow_right₀ hbk (Nat.mul_le_mul_right k (by omega))
  rcases lt_or_ge r r₀ with hs | hs
  · refine (info_small k hν (hA.trans (grow (hR.trans (Nat.mul_le_mul_left K hs.le)))) hdA).trans ?_
    have h₁ : 2*(K*r₀)+1 ≤ c'*k := by
      have h₂ : K*r₀ ≤ K*(141*k*(2*L₀+2)) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ hq141)
      have e₁ : 2*(K*(141*k*(2*L₀+2))) = 282*K*(2*L₀+2)*k := by ring
      have e₂ : c'*k = 282*K*(2*L₀+2)*k + k := by unfold c'; ring
      omega
    have h₂ : (2*((K*r₀ : ℕ):ℝ)+1) ≤ ((b*k : ℕ):ℝ) := by
      have : 2*(K*r₀)+1 ≤ b*k := h₁.trans (Nat.mul_le_mul_right k (by omega))
      exact_mod_cast this
    have h₃ : 4 * (betaChi * 6) ≤ ((b*k : ℕ):ℝ) := by
      refine he.trans ?_
      have : e ≤ b*k := (show e ≤ b by omega).trans (Nat.le_mul_of_pos_right b hk)
      exact_mod_cast this
    have hβ := Threshold.betaChi_pos.le
    have h₄ : 4 * (betaChi * (6 * (2*((K*r₀ : ℕ):ℝ)+1)^3)) ≤ ((b*k : ℕ):ℝ)^4 := by
      have := mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
      calc
        _ = 4 * (betaChi * 6) * (2*((K*r₀ : ℕ):ℝ)+1)^3 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    refine (pow_le_pow_left₀ (by positivity) h₄ k).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hbk (by omega)).trans final
  let L := (r/q-1)/2
  have hq : 0 < q := by omega
  have hdiv : 2*L₀+2 ≤ r/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hs)
  have hL : L₀ ≤ L := by omega
  have hw : width L ≤ r/q := by unfold width; omega
  have hw' : r/q ≤ width L + 1 := by unfold width; omega
  have hw₁ : 1 ≤ width L := by unfold width; omega
  have hrq : q * width L ≤ r := (Nat.mul_le_mul_left q hw).trans (Nat.mul_div_le r q)
  have hrq' : r ≤ q * (3 * width L) :=
    (Nat.lt_mul_div_succ r hq).le.trans (Nat.mul_le_mul_left q (by omega))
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
  choose M c U hM hM' hc hwall using fun s => shell_shield hν (hl s).1 hJ hA hC hJA (hl s).2.2.1 (hl s).2.2.2
  have hMM (s) : M s ≤ M' := (hM' s).trans (Nat.pow_le_pow_left (by have := (hl s).2.1; omega) 3)
  let o (s : Fin (2*k)) (j : ℕ) := center z L (3 • c s j)
  let r' (i : I) := slip ν J A C L (M i.1) (o i.1) (U i.1) (i.2.map fun p => (p.1.val,p.2))
  have hsep (s t : Fin (2*k)) (hst : s ≠ t) (i j : ℕ) (hi : i < M s) (hj : j < M t) :
      64 < ‖3 • c s i - 3 • c t j‖ := by
    rcases lt_or_gt_of_ne (fun he => hst (Fin.ext he) : s.val ≠ t.val) with h | h
    · exact separate_shells (hc s i hi) (hc t j hj) (by unfold l; omega)
    · rw [norm_sub_rev]
      exact separate_shells (hc t j hj) (hc s i hi) (by unfold l; omega)
  have key := moment_of_walls (μ := ν.toMeasure) (f := info ν J C A) (κ := ℕ) (I := I) (M := M') hD
    (T := fun s => range (M s))
    (S := fun s j σ => surprise (o s j) L (free (o s j) L (past J (U s) j)) (U s j) σ + 1) (r := r')
    (fun s => nonempty_range_iff.mpr (hM s).ne') (fun s => (card_range _).trans_le (hMM s))
    (fun s j σ => le_add_of_nonneg_left (le_max_right _ _)) (fun i hi => ⟨?_,?_⟩) (fun i σ => slip_pos _ σ)
    (fun i => (hwall i.1).slip_mean hν _) (fun s σ => ?_) (info_negative hν hdA)
  · refine key.trans ((growth hk (show 2 ≤ b by omega) ?_ ?_ hD (hd.trans ?_)).trans final)
    · have hM₀ : M' ≤ (a*k)^3 := Nat.pow_le_pow_left (by
        have h₂ : K*q ≤ K*(141*k) := Nat.mul_le_mul_left K hq141
        have e₁ : 2*(K*(141*k)) = 282*K*k := by ring
        have e₂ : a*k = 282*K*k + 95*k := by unfold a; ring
        omega) 3
      have hcard : Fintype.card I = 2*k*(M'*2+1) := by simp [I]
      have h₂ : 1 ≤ (a*k)^3 := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hk)
      have h₃ : Fintype.card I + 1 ≤ 7*k*(a*k)^3 := by
        rw [hcard]
        have h₄ : M'*2+1 ≤ 3*(a*k)^3 := by omega
        have h₅ : 2*k*(M'*2+1) ≤ 2*k*(3*(a*k)^3) := Nat.mul_le_mul_left _ h₄
        have e₁ : 2*k*(3*(a*k)^3) = 6*(k*(a*k)^3) := by ring
        have e₂ : 7*k*(a*k)^3 = 7*(k*(a*k)^3) := by ring
        have h₆ : 1 ≤ k*(a*k)^3 := Nat.mul_pos hk h₂
        omega
      refine h₃.trans ?_
      have h₄ : 7*k ≤ b*k := Nat.mul_le_mul_right k (by omega)
      have h₅ : (a*k)^3 ≤ (b*k)^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_right k (by omega)) 3
      exact (Nat.mul_le_mul h₄ h₅).trans_eq (by ring)
    · refine Nat.pow_le_pow_left ?_ 3
      have h₂ : K*q ≤ K*(141*k) := Nat.mul_le_mul_left K hq141
      have e₁ : 2*(K*(141*k)) = 282*K*k := by ring
      have e₂ : a*k = 282*K*k + 95*k := by unfold a; ring
      have h₃ : a*k ≤ b*k := Nat.mul_le_mul_right k (by omega)
      omega
    · have : d ≤ b := by omega
      exact_mod_cast this
  · exact (continuous_finsetProd _ fun s _ => (continuous_surprise _ _ _ _).add continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · have hi' (s) := mem_range.mp (hi s)
    exact hL₀ L hL z (fun s => 3 • c s (i s)) (fun s => free (o s (i s)) L (past J (U s) (i s))) (fun s => U s (i s))
      (fun s t hst => hsep s t hst _ _ (hi' s) (hi' t)) (fun s => (hwall s).rect _ (hi' s))
      (fun s => ((hwall s).piece (hi' s)).trans inter_subset_left) fun s => (hwall s).small _ (hi' s)
  · refine ((hwall s).upper (hMM s) σ).trans (add_le_add ?_ ?_)
    · exact sum_le_sum fun j _ => le_add_of_nonneg_right zero_le_one
    · rw [Fintype.sum_prod_type]
      exact single_le_sum (f := fun s => ∑ i, max (Real.log (r' (s,i) σ)) 0)
        (fun s _ => sum_nonneg fun i _ => le_max_right _ _) (mem_univ s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
