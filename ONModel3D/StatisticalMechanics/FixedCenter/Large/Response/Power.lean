module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Dyadic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Seam

/-! The exponent 1/125 for the response of a dyadic torus to a homogeneous
field at zero spontaneous magnetization, uniform-phase-diagram/ordering/bubble.md,
(1) and lines 76–80. The volume tends to infinity at a fixed field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory Filter LeeYang PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {e b c : Fin N}

theorem paired (hβ : 0 ≤ β) (hbe : e ≠ b) (hcb : c ≠ b) (hce : c ≠ e) : Paired β e b c := by
  intro k h _ _ i j
  have := Plane.double_pair_le (I := DyadicTorus k) (u := Prod.fst)
    (v := target (dyadicProjection k)) (J := fun _ => β) hcb.symm hbe hce.symm (fun _ => hβ)
      (fun _ => h) i j
  have hH : (fun σ : DyadicTorus k → Spin N => LayerBridge.Capacity.exchange Prod.fst
      (target (dyadicProjection k)) (fun _ => β) σ + projection (fun _ => h) e σ) =
        tilt β (dyadicProjection k) e h := by
    rw [tilt_eq_energy]
    funext σ
    simp [Plane.energy]
  rw [hH, mean_pair] at this
  refine Eq.trans_le (congrArg _ (funext fun σ => ?_)) this
  simp only [quadruple]
  ring

theorem eventually_dyadic_injOn (S : Finset Site) :
    ∀ᶠ k in atTop, Set.InjOn (dyadicProjection k) (S : Set Site) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ x ∈ S, ∀ i, (x i).natAbs ≤ r := by
    refine ⟨S.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx i => ?_⟩
    exact (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun x : Site => Finset.univ.sup fun i => (x i).natAbs) hx)
  filter_upwards [eventually_ge_atTop (2 * r + 1)] with k hk x hx y hy hxy
  funext i
  have h1 : ((x i : ℤ) : ZMod (2^(k+2))) = (y i : ℤ) := congrFun hxy i
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h1
  have h2 : 2 * r + 1 < 2^(k+2) := by
    have := Nat.lt_two_pow_self (n := k)
    have h3 : 2^k ≤ 2^(k+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : ((2^(k+2) : ℕ) : ℤ) ∣ y i - x i := h1
  have h5 := hr x hx i
  have h6 := hr y hy i
  by_contra hne
  have h7 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) ((dvd_abs _ _).mpr h4)
  have h8 : |y i - x i| ≤ 2 * r := by
    rw [abs_le]
    omega
  have h9 : ((2 * r + 1 : ℕ) : ℤ) < ((2^(k+2) : ℕ) : ℤ) := by exact_mod_cast h2
  push_cast at h7 h9
  omega

theorem tendsto_card : Tendsto (fun k => (Fintype.card (DyadicTorus k) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  rw [show Fintype.card (DyadicTorus k) = (2^(k+2))^3 by
    simp [DyadicTorus]]
  have h1 := Nat.lt_two_pow_self (n := k)
  have h2 : 2^k ≤ (2^(k+2))^3 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.le.trans h2

/-- The response of the dyadic tori. -/
theorem exists_dyadic_bound (hN : 2 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hbe : e ≠ b) (hcb : c ≠ b) (hce : c ≠ e) (hP : Projected β e b c) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ᶠ k in atTop, level β (dyadicProjection k) e h ≤ C * h^(1/125:ℝ) := by
  obtain ⟨K, hK, hsum⟩ := exists_pair_sum_sq_le (N := N) hβ
  let L := 72 * (N:ℕ) * K^(1/18:ℝ)
  have hL : 0 < L := by
    have : (0:ℝ) < (N:ℕ) := by exact_mod_cast N.pos
    positivity
  let C := (2 * L)^(36/125:ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun h hh h1 => ?_⟩
  let q := C * h^(1/125:ℝ)
  have hq : 0 < q := by positivity
  obtain ⟨s, hs, hsh, hgap⟩ := exists_gap_le (N := N) hβ hz (p := dyadicProjection)
    eventually_dyadic_injOn e c (ε := q^4/2) (by positivity) hh
  have hv : ∀ᶠ k in atTop, 1 / (s * Fintype.card (DyadicTorus k)) ≤ Real.sqrt (s * q) := by
    have ht : Tendsto (fun k => 1 / (s * (Fintype.card (DyadicTorus k) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_card.const_mul_atTop hs)
    exact (ht.eventually_lt_const (Real.sqrt_pos.mpr (by positivity))).mono fun k hk => hk.le
  filter_upwards [hgap, hv] with k hk hvk
  by_contra hc
  let m := level β (dyadicProjection k) e h
  have hqm : q < m := lt_of_not_ge hc
  have hm : 0 < m := hq.trans hqm
  have hinc := gap_increase hN hβ.le hbe hcb hce hP (paired hβ.le hbe hcb hce) hK k
    (fun t ht => hsum k e c t hce ht) hs hsh h1 rfl hm
      (hvk.trans (Real.sqrt_le_sqrt (by gcongr)))
  have hlow := level_pow_le (dyadicProjection k) hβ.le hh.le hce.symm (a := c)
  have h4 : q^4 ≤ m^4 := pow_le_pow_left₀ hq.le hqm.le 4
  have h5 : m^4 ≤ 2 * L * m^(19/36:ℝ) * h^(1/36:ℝ) := by
    have : m^4 ≤ q^4/2 + L * m^(19/36:ℝ) * h^(1/36:ℝ) := (hlow.trans hinc).trans (by
      have := add_le_add_right hk (L * m^(19/36:ℝ) * h^(1/36:ℝ))
      linarith)
    linarith
  have h6 : m^(125/36:ℝ) ≤ 2 * L * h^(1/36:ℝ) := by
    have h7 : m^4 = m^(19/36:ℝ) * m^(125/36:ℝ) := by
      rw [← Real.rpow_add hm, ← Real.rpow_natCast]
      norm_num
    rw [h7] at h5
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hm (19/36))
    linarith
  have h8 : m ≤ (2 * L)^(36/125:ℝ) * h^(1/125:ℝ) := by
    have h9 := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0:ℝ) ≤ 36/125)
    rw [← Real.rpow_mul hm.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hh.le] at h9
    norm_num at h9 ⊢
    exact h9
  have h10 : 0 < h^(1/125:ℝ) := by positivity
  have h11 : q = (2 * L)^(36/125:ℝ) * h^(1/125:ℝ) + h^(1/125:ℝ) := by
    simp only [q, C]
    ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
