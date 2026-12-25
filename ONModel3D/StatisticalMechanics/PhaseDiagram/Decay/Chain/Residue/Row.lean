module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Site

/-! Words of labels at single sites do not change in the limit if their sites are moved by a
bounded number of steps: ordinary labels by `site_move`, and one double label beyond all the
others by `word_slide`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m : ℕ} {K : Fin m → Bool × Bool} {p : Fin m → Space} {q : Space} {a : Fin 3}

/-- The sites of the points `p`, moved by `t`. -/
def spots (p : Fin m → Space) (t : Fin m → Site) (R : ℕ) (l : Fin m) : Site := corner R (p l) + t l

theorem row_perm (K : Fin m → Bool × Bool) (x : Fin m → Site) (l : Fin m) :
    (row K x).Perm (mark ((K l).1,(K l).2,x l) ::
      ((List.finRange m).erase l).map fun l' => mark ((K l').1,(K l').2,x l')) := by
  have h := (List.perm_cons_erase (List.mem_finRange l)).map
    fun l' => mark ((K l').1,(K l').2,x l')
  rw [row,List.ofFn_eq_map]
  exact h

theorem mean_perm {V W : List Atom} (h : V.Perm W) (R : ℕ) :
    mean i j ν R V = mean i j ν R W := by
  simp only [mean,value]
  refine congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_))
  exact (h.map _).prod_eq

theorem spots_near (p : Fin m → Space) (t : Fin m → Site) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ ∀ l, ‖point R (spots p t R l) - p l‖ ≤ ρ := by
  have h1 : ∀ᶠ R : ℕ in atTop, (2 + 2 * ‖t‖) / ρ ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1,eventually_ge_atTop 1] with R h2 hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  refine ⟨hR,fun l => (near_point hR _ _).trans ?_⟩
  rw [div_le_iff₀ hρ] at h2
  rw [div_le_iff₀ hR']
  linarith [norm_le_pi_norm t l]

/-- One ordinary label moves. -/
theorem row_one (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ l l', l ≠ l' → p l a ≠ p l' a) (t : Fin m → Site) {l : Fin m} (hl : (K l).1 = false)
    (v : Site) : Tendsto (fun R => mean i j ν R (row K (spots p (Function.update t l v) R)) -
      mean i j ν R (row K (spots p t R))) atTop (𝓝 0) := by
  obtain ⟨γ,hγ,h1⟩ := exists_lower (fun z : Fin m × Fin m => |p z.1 a - p z.2 a|)
    (fun z => z.1 ≠ z.2) fun z hz => abs_pos.mpr (sub_ne_zero.mpr (ha _ _ hz))
  let W (R : ℕ) := ((List.finRange m).erase l).map fun l' => mark ((K l').1,(K l').2,spots p t R l')
  have key (v : Site) (η : ℝ) (hη : 0 < η) := site_move h hij hf (p l) a v m
    (Λ := ‖p‖ + γ / 4) (D := 1) (by positivity : 0 < γ / 4) (by positivity : 0 < γ / 2) hη
  have hs (v : Site) (hv : ∀ l', l' ≠ l → Function.update t l v l' = t l') (R : ℕ) :
      mean i j ν R (row K (spots p (Function.update t l v) R)) =
        mean i j ν R (.site (K l).2 (corner R (p l) + v) :: W R) := by
    rw [mean_perm (row_perm K _ l)]
    congr 2
    · simp [mark,hl,spots]
    · refine List.map_congr_left fun l' hl' => ?_
      have h2 := ((List.nodup_finRange m).mem_erase_iff.mp hl').1
      simp only [spots,hv l' h2]
  have hv (v : Site) (l' : Fin m) (h2 : l' ≠ l) : Function.update t l v l' = t l' :=
    Function.update_of_ne h2 _ _
  have ht : Function.update t l (t l) = t := Function.update_eq_self l t
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [key v (η / 3) (by positivity),key (t l) (η / 3) (by positivity),
    spots_near p t (by positivity : 0 < γ / 4)] with R k1 k2 ⟨hR,k3⟩
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hW : (W R).length ≤ m := by
    simp only [W,List.length_map]
    exact (List.length_erase_le).trans (by simp)
  have hS : Spread (γ / 4) (‖p‖ + γ / 4) 1 R (W R) := by
    refine (row_spread (K := K) hR k3 fun l₁ l₂ h12 => ?_).sublist ?_
    · have := h1 (l₁,l₂) h12
      have h3 := Tensor.abs_apply_le (p l₁ - p l₂) a
      rw [PiLp.sub_apply] at h3
      linarith
    · rw [row,List.ofFn_eq_map]
      exact (List.erase_sublist).map _
  have hd : ∀ e ∈ W R, ∀ x ∈ e.region, γ / 2 * R ≤ |x a - p l a * R| := by
    intro e he x hx
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp he
    have h2 := ((List.nodup_finRange m).mem_erase_iff.mp hl').1
    rw [mark_region hx]
    change _ ≤ |(spots p t R l' a : ℝ) - _|
    have h3 := site_coord hR (k3 l') a
    have h4 := h1 (l',l) h2
    have h7 : 0 ≤ γ * R := by positivity
    have h5 : γ * R ≤ |p l' a * R - p l a * R| := by
      rw [← sub_mul,abs_mul,Nat.abs_cast]
      gcongr
    have h6 := abs_sub_le (p l' a * R) (spots p t R l' a) (p l a * R)
    rw [abs_sub_comm (p l' a * R) (spots p t R l' a : ℝ)] at h6
    linarith
  have m1 := k1 (K l).2 _ hW hS hd
  have m2 := k2 (K l).2 _ hW hS hd
  have e1 := hs v (hv v) R
  have e2 := hs (t l) (hv _) R
  rw [ht] at e2
  rw [Real.dist_eq,sub_zero,e1,e2]
  rw [abs_le] at m1 m2
  rw [abs_lt]
  constructor <;> linarith [m1.1,m1.2,m2.1,m2.2]

/-- Ordinary labels move. -/
theorem row_move (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ l l', l ≠ l' → p l a ≠ p l' a) (t t' : Fin m → Site)
    (ht : ∀ l, (K l).1 = true → t' l = t l) :
    Tendsto (fun R => mean i j ν R (row K (spots p t' R)) - mean i j ν R (row K (spots p t R)))
      atTop (𝓝 0) := by
  classical
  have key (S : Finset (Fin m)) : Tendsto (fun R => mean i j ν R (row K (spots p (S.piecewise t' t) R)) -
      mean i j ν R (row K (spots p t R))) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert l S hl ih =>
      rw [Finset.piecewise_insert]
      by_cases hk : (K l).1 = true
      · rw [ht l hk]
        have h1 : Function.update (S.piecewise t' t) l (t l) = S.piecewise t' t := by
          have h2 : t l = S.piecewise t' t l := by rw [Finset.piecewise_eq_of_notMem _ _ _ hl]
          rw [h2,Function.update_eq_self]
        rwa [h1]
      · have h1 := (row_one h hij hf ha (S.piecewise t' t) (by simpa using hk) (t' l)).add ih
        rw [add_zero] at h1
        exact h1.congr fun R => by ring
  have h1 := key Finset.univ
  rwa [Finset.piecewise_univ] at h1

/-- A double label beyond all the others moves away from them. -/
theorem pole_slide (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ l l', l ≠ l' → p l a ≠ p l' a) (hq : ∀ l, p l a < q a) (s : Bool) (t : ℕ) :
    Tendsto (fun R => mean i j ν R (row K (spots p 0 R) ++ [.pole s (corner R q + Pi.single a (t:ℤ))]) -
      mean i j ν R (row K (spots p 0 R) ++ [.pole s (corner R q)])) atTop (𝓝 0) := by
  obtain ⟨γ₁,hγ₁,h1⟩ := exists_lower (fun z : Fin m × Fin m => |p z.1 a - p z.2 a|)
    (fun z => z.1 ≠ z.2) fun z hz => abs_pos.mpr (sub_ne_zero.mpr (ha _ _ hz))
  obtain ⟨γ₂,hγ₂,h2⟩ := exists_lower (fun l : Fin m => q a - p l a) (fun _ => True)
    fun l _ => sub_pos.mpr (hq l)
  let γ := min γ₁ γ₂ / 4
  have hγ : 0 < γ := by positivity
  have g1 : 4 * γ ≤ γ₁ := by
    have := min_le_left γ₁ γ₂
    simp only [γ]
    linarith
  have g2 : 4 * γ ≤ γ₂ := by
    have := min_le_right γ₁ γ₂
    simp only [γ]
    linarith
  let L := ‖p‖ + ‖q‖ + 3 * γ
  have hL : 0 ≤ L := by positivity
  obtain ⟨M,R₀,hM,h3⟩ := word_slide (hf.bounded h hij) h (m + 1) hγ hγ hL 1
  have h4 : ∀ᶠ R : ℕ in atTop, 1 / γ ≤ (R:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h5 : Tendsto (fun R : ℕ => M * ((t:ℝ) / R)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (t:ℝ)).const_mul M
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [spots_near p 0 hγ,spots_near (fun _ : Fin 1 => q) 0 hγ,h4,
    eventually_ge_atTop R₀] with R ⟨hR,k1⟩ ⟨_,k2⟩ k3 hR₀
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have k4 : 1 ≤ γ * R := by
    rwa [div_le_iff₀' hγ] at k3
  have hqs := k2 0
  simp only [spots,Pi.zero_apply,add_zero] at hqs
  let k : ℤ := ⌊(2 * q a - 4 * γ) * R⌋
  have hk1 : (k:ℝ) ≤ (2 * q a - 4 * γ) * R := Int.floor_le _
  have hk2 : (2 * q a - 4 * γ) * R < k + 1 := Int.lt_floor_add_one _
  have hqa : |q a| ≤ ‖q‖ := Tensor.abs_apply_le q a
  have hqR := mul_le_mul_of_nonneg_right hqa hR'.le
  have hpR : 0 ≤ ‖p‖ * R := by positivity
  have hγR : 0 ≤ γ * R := by positivity
  have hqR1 := mul_le_mul_of_nonneg_right (neg_abs_le (q a)) hR'.le
  have hqR2 := mul_le_mul_of_nonneg_right (le_abs_self (q a)) hR'.le
  have h6 := h3 R hR₀ (.axis a) (row K (spots p 0 R)) [.pole s (corner R q)] k t
    (by simp [row]) (by simp) (((row_spread (K := K) hR k1 fun l l' hl => by
      have := h1 (l,l') hl
      have h7 := Tensor.abs_apply_le (p l - p l') a
      rw [PiLp.sub_apply] at h7
      linarith).mono le_rfl (by simp only [L]; linarith [norm_nonneg q]))) ⟨by
        simp only [List.mem_singleton,forall_eq,Atom.region,Finset.mem_singleton]
        refine ⟨le_rfl,site_norm hR ?_⟩
        have := norm_le_norm_sub_add (point R (corner R q)) q
        simp only [L]
        linarith [norm_nonneg p],List.pairwise_singleton _ _⟩ (by
      simp only [L]
      rw [abs_le]
      constructor <;> nlinarith) (fun d hd x hx => by
      obtain ⟨l,rfl⟩ := mem_row hd hx
      have h7 := (abs_le.mp (site_coord hR (k1 l) a)).2
      have h8 := mul_le_mul_of_nonneg_right (h2 l trivial) hR'.le
      have h9 := mul_le_mul_of_nonneg_right g2 hR'.le
      rw [Normal.axis_ht]
      push_cast
      linarith) (fun d hd x hx => by
      rw [List.mem_singleton.mp hd] at hx
      rw [Finset.mem_singleton.mp hx,Normal.axis_ht]
      have h7 := (abs_le.mp (site_coord hR hqs a)).1
      push_cast
      linarith)
  rw [Real.norm_eq_abs]
  refine le_of_eq_of_le ?_ h6
  congr 5
  simp only [Atom.push,Normal.axis]
  rw [add_comm]
  congr 3
  ext l
  simp [Pi.single_apply]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
