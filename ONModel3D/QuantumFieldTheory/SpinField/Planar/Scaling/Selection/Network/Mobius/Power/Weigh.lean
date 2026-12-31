module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Power.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The bound of all marked diagrams at a conformal cluster law. Each endpoint
costs one constant and each mark gains the requested power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Finset
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel Measured)
open Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Diagram.Forest (children subtree roots length)

namespace Table.Power

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ A₀ A : ℝ} {B m : ℕ} {κ : Type} [Fintype κ] {k : Kit κ}

/-- Every marked diagram is bounded by one constant for each endpoint and
by the requested power of the scale for each mark. The constant does not
depend on the diagram. -/
theorem diagram_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    (sys : Letter.Packet.Field.Radial.System Q Δ) (hA₀ : 0 ≤ A₀) (hA : 4096 ≤ A)
    (hB : A^2 < B) (hk : Works m k hν F p Q Δ A₀ B) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (s : Shape) (x : Data s), Valid A B x →
      |diagram (normalizedKernel Q) Δ k B x| ≤
        C₀^endpoints s * ((B:ℝ)⁻¹)^(m * marks s) := by
  classical
  obtain ⟨C,hC,hc⟩ := branch_set hν
  obtain ⟨L,hL,hl⟩ := leg_moved hν hS hp hw hQ sys.geometry.pair
  obtain ⟨V,hV,hv⟩ := value_bound hν
  have hA₁ : 1 < A := by linarith only [hA]
  have hApos : 0 < A := by linarith only [hA]
  have hBr : (1:ℝ) < B := by nlinarith only [hA,hB]
  have hBpos : (0:ℝ) < B := by linarith only [hBr]
  have hB₁ : 1 ≤ B := by exact_mod_cast hBr.le
  let q : ℝ := ((B:ℝ)⁻¹)^m
  have hq : 0 < q := by unfold q; positivity
  let T : ℝ := L + A₀ * (B:ℝ)^m + 1
  have hT : 0 < T := by unfold T; positivity
  have hTq : A₀ ≤ T*q := by
    have h₁ : (B:ℝ)^m * q = 1 := by
      unfold q
      rw [← mul_pow,mul_inv_cancel₀ hBpos.ne',one_pow]
    have h₂ : A₀ = (A₀ * (B:ℝ)^m) * q := by rw [mul_assoc,h₁,mul_one]
    rw [h₂]
    refine mul_le_mul_of_nonneg_right ?_ hq.le
    unfold T
    linarith only [hL]
  have hCT : 0 < C*T := mul_pos hC hT
  refine ⟨(V+1)*(C*T),by positivity,?_⟩
  intro s x hx
  let K := normalizedKernel Q
  let w (i : Branch s) : ℝ := (C*T) * q^length i
  have hw₀ (i) : 0 < w i := mul_pos hCT (pow_pos hq _)
  let D : Finset (Branch s) := univ
  let W (i : Branch s) : ℝ := C⁻¹ * ∏ j ∈ subtree A B x D i, w j
  have hsize (i : Branch s) : 0 < size (B:ℝ) x (last i) := Diagram.positive hBpos x (last i)
  have hsize' (i : Branch s) : 0 < size (B:ℝ) x (first i) := Diagram.positive hBpos x (first i)
  have hu := unit_pos
  have hu₁ : unit = 1/1024 := rfl
  have hext (i : Branch s) : 0 < extent (B:ℝ) x i := by
    cases i with
    | inl i => exact hsize (.inl i)
    | inr i => exact mul_pos (hsize (.inr i)) hu
  have hextle (i : Branch s) : extent (B:ℝ) x i ≤ size (B:ℝ) x (last i) := by
    cases i with
    | inl i => exact le_rfl
    | inr i => exact mul_le_of_le_one_right (hsize (.inr i)).le (by rw [hu₁]; norm_num)
  have hprod (J : Finset (Branch s)) : C^J.card * ∏ j ∈ J, W j =
      ∏ j ∈ J, ∏ i ∈ subtree A B x D j, w i := by
    unfold W
    rw [prod_mul_distrib,prod_const,← mul_assoc,← mul_pow,mul_inv_cancel₀ hC.ne',one_pow,one_mul]
  have hsub (i : Branch s) : ∏ j ∈ subtree A B x D i, w j =
      w i * ∏ j ∈ children A B x D (some i), ∏ l ∈ subtree A B x D j, w l := by
    apply Additive.ofMul.injective
    simpa only [ofMul_mul,ofMul_prod] using
      (Diagram.Forest.sum_subtree hx hA₁ hB (D := D) (mem_univ i)
        (fun j => Additive.ofMul (w j))).symm
  have hsep (r : Option (Branch s)) {i j : Branch s} (hi : i ∈ children A B x D r)
      (hj : j ∈ children A B x D r) (hij : i ≠ j) :
      200*(extent (B:ℝ) x i + extent (B:ℝ) x j) <
        radius (center x (first i) - center x (first j)) := by
    have h₁ := Diagram.Forest.sibling_margin hx hA₁ hB hi hj hij (u := 200) (v := 200)
      (by linarith only [hA]) (by linarith only [hA])
    linarith only [h₁,hextle i,hextle j]
  have good (n : ℕ) : ∀ i : Branch s, (subtree A B x D i).card ≤ n →
      tree K Δ k B x n i ∈ Clean (Ball (center x (first i)) (extent (B:ℝ) x i)) ∧
        Moved hν F p Q Δ (tree K Δ k B x n i) (center x (first i)) (extent (B:ℝ) x i) (W i) := by
    induction n with
    | zero =>
      intro i hi
      have : i ∈ subtree A B x D i := Diagram.Forest.mem_subtree.mpr ⟨mem_univ i,Or.inl rfl⟩
      exact absurd (card_pos.mpr ⟨i,this⟩) (by omega)
    | succ n ih =>
      intro i hi
      cases i with
      | inl i =>
        let y := (x.1 i).1
        let r := (x.1 i).2.1.val
        have hr : 0 < r := (x.1 i).2.1.property
        have hz : radius (y - y) = 0 := by rw [sub_self]; exact radius_zero
        constructor
        · refine Submodule.smul_mem _ _ ?_
          have he : (MvPolynomial.X ((x.1 i).2.2,y) : Table) = word {((x.1 i).2.2,y)} := by
            rw [word,prod_singleton]
          change (MvPolynomial.X ((x.1 i).2.2,y) : Table) ∈ _
          rw [he]
          refine clean_word (fun v hv => ?_) (by simp)
          rw [mem_singleton.mp hv]
          change radius (y - y) < r
          rw [hz]
          exact hr
        · refine (hl (x.1 i).2.2 y y r hr (by rw [hz]; positivity)).mono ?_
          have h₁ : W (.inl i) = T := by
            unfold W
            rw [hsub,Diagram.Forest.no_child_leg hA₁ hB,prod_empty,mul_one]
            change C⁻¹ * ((C*T) * q^0) = T
            field_simp
          rw [h₁]
          unfold T
          have : 0 ≤ A₀ * (B:ℝ)^m := by positivity
          linarith only [this]
      | inr i =>
        let c := (x.2 i).1
        let R := (x.2 i).2.val
        have hR : 0 < R := (x.2 i).2.property
        let J := children A B x D (some (.inr i))
        have hfirst : size (B:ℝ) x (first (.inr i)) = R := by
          change R * (B:ℝ)^0 = R
          rw [pow_zero,mul_one]
        have hchild {j : Branch s} (hj : j ∈ J) := ih j (by
          have := Diagram.Forest.child_subtree_card_lt hA₁ hB hj
          omega)
        have hmargin {j : Branch s} (hj : j ∈ J) :
            radius (center x (first j) - c) + A * size (B:ℝ) x (last j) < R/A := by
          have h := Diagram.Forest.child_margin hA₁ hB hj
          rw [hfirst,radius_comm] at h
          exact h
        have hRA : R/A ≤ R*unit/4 := by
          rw [hu₁,div_le_iff₀ hApos]
          nlinarith only [mul_le_mul_of_nonneg_left hA hR.le]
        have hP := hc hQ J (fun j => center x (first j)) (extent (B:ℝ) x) W
          (fun j => tree K Δ k B x n j) (c := c) (r := R*unit) (mul_pos hR hu) (fun j _ => hext j)
          (fun j hj => (hchild hj).1) (fun i hi j hj hij => hsep _ hi hj hij)
          (fun j hj => by
            have h₁ := hmargin hj
            have h₂ := mul_pos hApos (hsize j)
            linarith only [h₁,h₂,hRA])
          (fun j hj => by
            have h₁ := hmargin hj
            have h₂ := radius_nonneg (center x (first j) - c)
            have h₃ := mul_le_mul_of_nonneg_right hA (hsize j).le
            have h₄ := hsize j
            have h₅ := mul_pos hR hu
            linarith only [h₁,h₂,h₃,h₄,h₅,hRA,hextle j])
          (fun j hj => (hchild hj).2)
        have hrun := run_moved hk hB₁ hR hP.2 hP.1 (s.2.2 i)
        have he : tree K Δ k B x (n+1) (.inr i) =
            run K Δ k B c R (s.2.2 i + 1) (∏ j ∈ J, tree K Δ k B x n j) := by
          have hJ : kids (B:ℝ) x (some (.inr i)) = J := kids_eq hA₁ hB hx _
          change run K Δ k B c R (s.2.2 i + 1) (∏ j ∈ kids (B:ℝ) x (some (.inr i)), _) = _
          rw [hJ]
        rw [he]
        refine ⟨hrun.1,hrun.2.mono ?_⟩
        rw [hprod]
        have h₁ : W (.inr i) = T * q^(s.2.2 i + 1) *
            ∏ j ∈ J, ∏ l ∈ subtree A B x D j, w l := by
          unfold W
          rw [hsub]
          change C⁻¹ * ((C*T) * q^(s.2.2 i + 1) * _) = _
          field_simp
          rfl
        rw [h₁,← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => prod_nonneg fun l _ => (hw₀ l).le)
        change A₀ * q^(s.2.2 i) ≤ _
        rw [pow_succ,mul_comm (q^_) q,← mul_assoc]
        exact mul_le_mul_of_nonneg_right hTq (pow_nonneg hq.le _)
  have hcard (i : Branch s) : (subtree A B x D i).card ≤ Fintype.card (Branch s) :=
    card_le_univ _
  let J := roots A B x D
  obtain ⟨r,hr,hr₁,hr₂⟩ : ∃ r : ℝ, 0 < r ∧ (∀ i ∈ J, radius (center x (first i) - 0) ≤ r/4) ∧
      ∀ i ∈ J, 64 * extent (B:ℝ) x i ≤ r := by
    let r := 1 + ∑ i ∈ J, (4*radius (center x (first i) - 0) + 64*extent (B:ℝ) x i)
    have hterm (i : Branch s) : 0 ≤ 4*radius (center x (first i) - 0) + 64*extent (B:ℝ) x i := by
      have := radius_nonneg (center x (first i) - 0)
      have := hext i
      positivity
    have hle (i) (hi : i ∈ J) : 4*radius (center x (first i) - 0) + 64*extent (B:ℝ) x i ≤ r :=
      (single_le_sum (fun j _ => hterm j) hi).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨r,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hterm i),
      fun i hi => ?_,fun i hi => ?_⟩
    · linarith only [hle i hi,hext i]
    · linarith only [hle i hi,radius_nonneg (center x (first i) - 0)]
  have hP := hc hQ J (fun j => center x (first j)) (extent (B:ℝ) x) W
    (fun j => tree K Δ k B x (Fintype.card (Branch s)) j) (c := 0) (r := r) hr (fun j _ => hext j)
    (fun j _ => (good _ j (hcard j)).1) (fun i hi j hj hij => hsep none hi hj hij) hr₁ hr₂
    (fun j _ => (good _ j (hcard j)).2)
  rw [hprod] at hP
  have hall : ∏ j ∈ J, ∏ i ∈ subtree A B x D j, w i = (C*T)^endpoints s * q^marks s := by
    have h₁ : ∏ j ∈ J, ∏ i ∈ subtree A B x D j, w i = ∏ j ∈ D, w j := by
      apply Additive.ofMul.injective
      simpa only [ofMul_prod] using
        Diagram.Forest.sum_roots_subtree hx hA₁ hB D (fun j => Additive.ofMul (w j))
    rw [h₁]
    simp only [w,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,D,card_univ,
      Diagram.Forest.card_branch,Diagram.Forest.sum_length,mul_pow]
  have hkids : kids (B:ℝ) x none = J := kids_eq hA₁ hB hx none
  have hdiag : diagram K Δ k B x =
      value K (∏ j ∈ J, tree K Δ k B x (Fintype.card (Branch s)) j) := by
    rw [diagram,hkids]
  have hqm : q^marks s = ((B:ℝ)⁻¹)^(m * marks s) := by
    unfold q
    rw [← pow_mul]
  rw [hdiag,← hqm]
  by_cases h₀ : endpoints s = 0
  · have hempty : IsEmpty (Branch s) := by
      rw [← Fintype.card_eq_zero_iff,Diagram.Forest.card_branch,h₀]
    have hJ : J = ∅ := eq_empty_of_isEmpty J
    have hm : marks s = 0 := by
      rw [← Diagram.Forest.sum_length]
      exact sum_eq_zero fun i _ => isEmptyElim i
    rw [hJ,prod_empty,value_one hν hS hp hQ,h₀,hm,pow_zero,pow_zero,one_mul,abs_one]
  · have h₁ := hv hS hp hQ sys.geometry.conformal hr hP.2 hP.1
    rw [hall] at h₁
    refine h₁.trans ?_
    have h₂ : V ≤ (V+1)^endpoints s :=
      (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith only [hV]) h₀)
    rw [mul_pow (V+1),mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end Table.Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
