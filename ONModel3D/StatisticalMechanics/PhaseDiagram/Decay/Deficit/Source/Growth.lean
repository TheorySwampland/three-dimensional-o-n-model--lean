module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Bulk

/-! The ordinary axial values inside a record, twoplane/regular.md (1), with the
exponent `2 * ρ`. A double label with one near and one far end is compared with
two far ends by the triangle inequality of the tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open Tensor (shell)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The triangle inequality of the normalized tables with one double label. -/
theorem triple_triangle (h : BoundaryState β ν) (hij : i ≠ j) (u v d : Site) :
    triple i j ν 0 u v * charge i j 1 ν d ≤
      2 * (triple i j ν 0 u d * charge i j 1 ν v + triple i j ν 0 v d * charge i j 1 ν u) := by
  have p := profile h hij
  have hs := (Product.exchange hij h).slide 0 {0} u v 0 d
  have h1 (a b : Site) : table i j ν (a ::ₘ b ::ₘ 0) (0 ::ₘ {0}) = triple i j ν 0 a b := p.flip _ _
  have h2 (a : Site) : table i j ν (a ::ₘ 0) {0} = charge i j 1 ν a := by
    refine (p.one a 0).trans ?_
    rw [zero_sub, p.even]
  rw [h1, h1, h1, h2, h2, h2] at hs
  have t1 := mul_nonneg (p.triple_nonneg 0 u v) (p.charge_nonneg d)
  have t2 := mul_nonneg (p.triple_nonneg 0 u d) (p.charge_nonneg v)
  have t3 := mul_nonneg (p.triple_nonneg 0 v d) (p.charge_nonneg u)
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt t1] at h3
  have h4 := Real.sq_sqrt t2
  have h5 := Real.sq_sqrt t3
  nlinarith [sq_nonneg (√(triple i j ν 0 u d * charge i j 1 ν v) -
    √(triple i j ν 0 v d * charge i j 1 ν u))]

/-- The triangle inequality for sums over sets of ends. -/
theorem triangle_sum (h : BoundaryState β ν) (hij : i ≠ j) (U V D : Finset Site) {A : ℝ}
    (hU : ∀ u ∈ U, charge i j 1 ν u ≤ A) (hV : ∀ v ∈ V, charge i j 1 ν v ≤ A) :
    (∑ u ∈ U, ∑ v ∈ V, triple i j ν 0 u v) * ∑ d ∈ D, charge i j 1 ν d ≤
      2 * A * (V.card * (∑ u ∈ U, ∑ d ∈ D, triple i j ν 0 u d) +
        U.card * ∑ v ∈ V, ∑ d ∈ D, triple i j ν 0 v d) := by
  have p := profile h hij
  have h1 : (∑ u ∈ U, ∑ v ∈ V, triple i j ν 0 u v) * ∑ d ∈ D, charge i j 1 ν d ≤
      ∑ u ∈ U, ∑ v ∈ V, ∑ d ∈ D, 2 * A * (triple i j ν 0 u d + triple i j ν 0 v d) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (hV v hv) (p.triple_nonneg 0 u d)
    have h3 := mul_le_mul_of_nonneg_left (hU u hu) (p.triple_nonneg 0 v d)
    linarith [triple_triangle h hij u v d]
  refine h1.trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- A table with one near end at an axis point. -/
theorem near_table (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t f : ℕ) (u : Site), 1 ≤ t → t ≤ f → f ≤ radius u →
      f ≤ radius (u - axis t) → triple i j ν 0 u (axis t) ≤
        C * envelope i j ν ρ t * √(axial i j ν (t / 4) * axial i j ν (f / 4)) := by
  have p := profile h hij
  obtain ⟨C, hC, hT⟩ := table_separated h hij hρ 3
  refine ⟨C, hC, fun t f u ht hf hu hd => ?_⟩
  have hR : radius (axis t) = t := radius_axis t
  have h1 := hT (I := Unit) (O := Bool) (fun _ => 0) (fun o => cond o u (axis t)) (fun _ => t)
    (fun o => cond o f t) (fun _ => ht) (fun k l hkl => (hkl rfl).elim)
    (fun _ o => by cases o <;> simp only [Bool.cond_true, Bool.cond_false, sub_zero, hR] <;> omega)
    (fun o _ => by cases o <;> simp only [Bool.cond_true, Bool.cond_false, sub_zero, hR] <;> omega)
    (fun o o' hoo => by
      have := radius_comm u (axis t)
      cases o <;> cases o' <;> simp only [Bool.cond_true, Bool.cond_false] <;> first | exact (hoo rfl).elim | omega)
    {()} ∅ ∅ {true, false}
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _) (by simp)
  have h2 : doubled (fun _ : Unit => (0:Site)) (fun o => cond o u (axis t)) {()} ∅ = {0, 0} := by
    simp [doubled]
  have h3 : doubled (fun _ : Unit => (0:Site)) (fun o => cond o u (axis t)) ∅ {true, false} =
      {u, axis t} := by
    simp [doubled]
  rw [h2, h3] at h1
  refine h1.trans_eq ?_
  rw [Finset.union_empty, Finset.empty_union, Finset.prod_singleton,
    Finset.prod_pair (by decide), Real.sqrt_mul (p.pos _).le]
  simp only [Bool.cond_true, Bool.cond_false]
  ring

/-- The axial values inside a record, first at the radii with a bounded ratio. -/
theorem axial_step (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C₀ : ℝ) :
    ∃ (q : ℕ) (Q K : ℝ) (R₀ : ℕ), 1 ≤ q ∧ 0 < Q ∧ 1 ≤ K ∧ 8 * q ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R →
        (∀ t : ℕ, 1 ≤ t → t ≤ R / q → axial i j ν t ≤
          Q * ((R:ℝ) / t) ^ ρ * √(axial i j ν (t / 4) * axial i j ν R)) ∧
        ∀ t : ℕ, R / q ≤ t → t ≤ R → axial i j ν t ≤ K * axial i j ν R := by
  have p := profile h hij
  obtain ⟨a, ha, L, c, hc, R₁, h₁⟩ := triple_average h hij hρ hρ' C₀
  obtain ⟨C, hC, h₂⟩ := near_table h hij hρ
  obtain ⟨q, hq⟩ := exists_nat_ge (max 1 (2 / a))
  have hq₁ : 1 ≤ q := by exact_mod_cast (le_max_left _ _).trans hq
  have hq₂ : 2 ≤ a * q := by
    have := (le_max_right _ _).trans hq
    rwa [div_le_iff₀' ha] at this
  obtain ⟨K, R₂, hK, -, h₃⟩ := record_comparable h hij hρ C₀ (16 * q)
  let B : ℝ := (2 * L + 1) ^ 3
  have hB : 0 < B := by positivity
  let Q := c⁻¹ * (4 * K * B ^ 2 * C * (|C₀| * √K)) + 1
  have hQ : 0 < Q := by positivity
  refine ⟨q, Q, K, max (8 * q) (max R₁ R₂), hq₁, hQ, hK, le_max_left _ _, fun R hR hrec => ?_⟩
  have hR₁ : 8 * q ≤ R := (le_max_left _ _).trans hR
  have hW := h₁ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR) hrec
  have hcomp := h₃ R (((le_max_right _ _).trans (le_max_right _ _)).trans hR) hrec
  set f := R / q with hf
  have hf₈ : 8 ≤ f := (Nat.le_div_iff_mul_le (by omega)).mpr hR₁
  have hfR : q * f ≤ R := Nat.mul_div_le R q
  have hRf : R < q * f + q := by
    have := Nat.div_add_mod R q
    have := Nat.mod_lt R (by omega : 0 < q)
    rw [← hf] at *
    omega
  have hf₄ : R ≤ 16 * q * (f / 4) := by
    have h4 : f + 1 ≤ 16 * (f / 4) := by omega
    calc R ≤ q * (f + 1) := by nlinarith
      _ ≤ q * (16 * (f / 4)) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  have hfR' : f ≤ R := Nat.div_le_self _ _
  have hup (t : ℕ) (ht : f / 4 ≤ t) (hu : t ≤ R) : axial i j ν t ≤ K * axial i j ν R :=
    (hcomp t (hf₄.trans (Nat.mul_le_mul_left _ ht)) (hu.trans (Nat.le_mul_of_pos_left _ (by omega)))).1
  refine ⟨fun t ht htf => ?_, fun t ht hu => hup t (by omega) hu⟩
  have hR₀ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have ht₀ : (0:ℝ) < t := by exact_mod_cast ht
  have hg := p.pos R
  have hb := p.double_pos R
  set S := shell a L R with hS
  have hmem {u : Site} (hu : u ∈ S) : 2 * f ≤ radius u := by
    have h4 := (mem_shell.mp hu).2
    have h5 : ((2 * f : ℕ) : ℝ) ≤ a * R := by
      have h6 : (q:ℝ) * f ≤ R := by exact_mod_cast hfR
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) f]
    exact_mod_cast h5.trans h4
  have hcard : (S.card : ℝ) ≤ B * R ^ 3 := by
    have h4 : S.card ≤ (2 * (L * R) + 1) ^ 3 :=
      (Finset.card_filter_le _ _).trans_eq (Product.card_box _)
    have h5 : (2 * (L * R) + 1 : ℝ) ≤ (2 * L + 1) * R := by
      have : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
      linarith
    calc (S.card : ℝ) ≤ (2 * (L * R) + 1 : ℝ) ^ 3 := by exact_mod_cast h4
      _ ≤ ((2 * L + 1) * R) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
      _ = _ := by unfold B; ring
  have hend (u : Site) (hu : u ∈ S) : charge i j 1 ν u ≤ K * axial i j ν R :=
    (p.axis_le u).trans ((p.anti (by have := hmem hu; omega : f ≤ radius u)).trans
      (hup f (by omega) hfR'))
  let E := C * (((R:ℝ) / t) ^ ρ * (|C₀| * double i j ν R)) *
    (√K * √(axial i j ν (t / 4) * axial i j ν R))
  have hE : 0 ≤ E := by positivity
  have htab (u : Site) (hu : u ∈ S) : triple i j ν 0 u (axis t) ≤ E := by
    have h4 := hmem hu
    have h5 : f ≤ radius (u - axis t) := by
      have h6 := radius_add (u - axis t) (axis t)
      rw [sub_add_cancel, radius_axis] at h6
      omega
    refine (h₂ t f u ht htf (by omega) h5).trans ?_
    have h7 : envelope i j ν ρ t ≤ ((R:ℝ) / t) ^ ρ * (|C₀| * double i j ν R) :=
      (envelope_scale ht (htf.trans hfR')).trans (mul_le_mul_of_nonneg_left
        (((record_iff (by omega)).mp hrec).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) hb.le)) (by positivity))
    have h8 : √(axial i j ν (t / 4) * axial i j ν (f / 4)) ≤
        √K * √(axial i j ν (t / 4) * axial i j ν R) := by
      rw [← Real.sqrt_mul (by linarith)]
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_left (hup (f / 4) le_rfl (by omega)) (p.pos (t / 4)).le
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left h7 hC.le) h8 (Real.sqrt_nonneg _) (by positivity)
  have htri := triangle_sum h hij S S {axis t} hend hend
  simp only [Finset.sum_singleton] at htri
  have hsum : ∑ u ∈ S, triple i j ν 0 u (axis t) ≤ B * R ^ 3 * E := by
    refine (Finset.sum_le_card_nsmul _ _ _ htab).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hE
  have hs₀ : 0 ≤ ∑ u ∈ S, triple i j ν 0 u (axis t) :=
    Finset.sum_nonneg fun _ _ => p.triple_nonneg _ _ _
  have hgt := p.pos t
  have h9 : c * (R:ℝ) ^ 6 * axial i j ν R * double i j ν R * axial i j ν t ≤
      4 * (K * axial i j ν R) * ((B * R ^ 3) * (B * R ^ 3 * E)) := by
    have h10 := mul_le_mul hcard hsum hs₀ (by positivity)
    have h11 : 0 ≤ K * axial i j ν R := by positivity
    calc _ ≤ (∑ u ∈ S, ∑ v ∈ S, triple i j ν 0 u v) * axial i j ν t :=
          mul_le_mul_of_nonneg_right hW hgt.le
      _ ≤ _ := htri
      _ = 4 * (K * axial i j ν R) * (S.card * ∑ u ∈ S, triple i j ν 0 u (axis t)) := by ring
      _ ≤ _ := by gcongr
  have hpos : 0 < c * ((R:ℝ) ^ 6 * axial i j ν R * double i j ν R) := by positivity
  have h12 : axial i j ν t ≤ (Q - 1) * ((R:ℝ) / t) ^ ρ * √(axial i j ν (t / 4) * axial i j ν R) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ = c * (R:ℝ) ^ 6 * axial i j ν R * double i j ν R * axial i j ν t := by ring
      _ ≤ _ := h9
      _ = _ := by
        unfold Q E
        field_simp
        ring
  refine h12.trans ?_
  gcongr
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
