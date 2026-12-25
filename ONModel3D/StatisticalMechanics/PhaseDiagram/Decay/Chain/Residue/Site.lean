module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Recursion

/-! An ordinary label may be moved by a bounded number of steps of the lattice, in every word
which is separated from it on one axis: the difference has a negligible potential,
decay-vanish.md, 四.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner norm_corner_le point_sub point_apply abs_apply_le norm_point_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {γ d Λ ε : ℝ} {u : Space}

/-- The site `corner R u` moved by `t`, minus the site itself. -/
def hop (u : Space) (t : Site) (R : ℕ) : Site →₀ ℝ :=
  Finsupp.single (corner R u + t) 1 - Finsupp.single (corner R u) 1

theorem hop_region {t : Site} {R : ℕ} {x : Site} (hx : x ∈ (hop u t R).support) :
    x = corner R u + t ∨ x = corner R u := by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hx | hx
  · exact .inl (Finset.mem_singleton.mp (Finsupp.support_single_subset hx))
  · exact .inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hx))

theorem hop_weight (u : Space) (t : Site) (R : ℕ) : ((hop u t R).sum fun _ r => |r|) ≤ 2 := by
  classical
  have h1 : (hop u t R).support ⊆ {corner R u + t,corner R u} := fun x hx => by
    rcases hop_region hx with rfl | rfl <;> simp
  rw [Finsupp.sum_of_support_subset _ h1 _ fun _ _ => abs_zero]
  have h2 (x : Site) : |hop u t R x| ≤ 1 := by
    rw [hop,Finsupp.sub_apply,Finsupp.single_apply,Finsupp.single_apply]
    split_ifs <;> simp
  calc _ ≤ ∑ x ∈ ({corner R u + t,corner R u} : Finset Site), (1:ℝ) := Finset.sum_le_sum fun x _ => h2 x
    _ = (({corner R u + t,corner R u} : Finset Site).card : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast Finset.card_le_two

theorem near_point {R : ℕ} (hR : 0 < R) (u : Space) (t : Site) :
    ‖point R (corner R u + t) - u‖ ≤ (2 + 2 * ‖t‖) / R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 := norm_corner_le hR u
  have h2 : ‖point R t‖ ≤ 2 * ‖t‖ / R := by
    refine (Tensor.norm_le_of_apply (b := ‖t‖ / R) (by positivity) fun l => ?_).trans_eq (by ring)
    rw [point_apply,abs_div,Nat.abs_cast]
    gcongr
    exact coord_le t l
  have h3 : point R (corner R u + t) - u = point R (corner R u) - u + point R t := by
    ext l
    simp only [PiLp.add_apply,PiLp.sub_apply,point_apply,Pi.add_apply]
    push_cast
    ring
  rw [h3,add_div]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem hop_point {t : Site} {R : ℕ} (hR : 0 < R) {x : Site} (hx : x ∈ (hop u t R).support) :
    ‖point R x - u‖ ≤ (2 + 2 * ‖t‖) / R := by
  rcases hop_region hx with rfl | rfl
  · exact near_point hR u t
  · exact (norm_corner_le hR u).trans (by gcongr; linarith [norm_nonneg t])

theorem potential_hop (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hK : Tensor.IsNewtonian i j ν fun n => n) (t : Site) {b : Fin 3} (hd : u b < d) (Λ : ℝ)
    (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, ∀ z : Site, ‖z‖ ≤ Λ * R → d * R ≤ z b →
      |potential i j ν (hop u t R) z| ≤ ε * axial i j ν R := by
  let γ := (d - u b) / 2
  have hγ : 0 < γ := by simp only [γ]; linarith
  let D := 2 + 2 * ‖t‖
  have hD : 0 < D := by positivity
  have h1 : ∀ᶠ R : ℕ in atTop, max (D / γ) (8 * D / (γ ^ 2 * ε)) ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hK γ (2 * |Λ| + ‖u‖ + γ) (ε / 4) hγ (by positivity),h1,eventually_ge_atTop 1]
    with R h6 h7 hR z hz hzb
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have ha := (Growth.profile h hij).pos R
  have k1 : D / R ≤ γ := by
    have := (le_max_left _ _).trans h7
    rw [div_le_iff₀ hγ] at this
    rw [div_le_iff₀ hR']
    linarith
  have k2 : 2 * (D / R) * (γ⁻¹ * γ⁻¹) ≤ ε / 4 := by
    have := (le_max_right _ _).trans h7
    rw [div_le_iff₀ (by positivity)] at this
    rw [← mul_inv,← div_eq_mul_inv,← mul_div_assoc,div_div,div_le_iff₀ (by positivity)]
    nlinarith
  have hzn : ‖point R z‖ ≤ 2 * |Λ| := Tensor.norm_le_of_apply (abs_nonneg _) fun l => by
    rw [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR']
    exact (coord_le z l).trans (hz.trans (by gcongr; exact le_abs_self _))
  have hzd : d ≤ point R z b := by
    rw [point_apply,le_div_iff₀ hR']
    exact hzb
  have key (x : Site) (hx : ‖point R x - u‖ ≤ D / R) :
      |charge i j 1 ν (z - x) / axial i j ν R - ‖point R (z - x)‖⁻¹| ≤ ε / 4 ∧
        γ ≤ ‖point R z - point R x‖ := by
    have h8 : γ ≤ ‖point R z - point R x‖ := by
      have h9 := (abs_le.mp ((abs_apply_le (point R x - u) b).trans (hx.trans k1))).2
      have h10 := (abs_le.mp (abs_apply_le (point R z - point R x) b)).2
      rw [PiLp.sub_apply] at h9 h10
      simp only [γ] at h9 ⊢
      linarith
    refine ⟨h6 _ (by rwa [point_sub]) ?_,h8⟩
    rw [point_sub]
    have h9 := norm_sub_le (point R z) (point R x)
    have h10 := norm_le_norm_sub_add (point R x) u
    linarith
  have hc : ‖point R (corner R u) - u‖ ≤ D / R :=
    (norm_corner_le hR u).trans (by gcongr; simp only [D]; linarith [norm_nonneg t])
  have hc' : ‖point R (corner R u + t) - u‖ ≤ D / R := near_point hR u t
  obtain ⟨m1,m2⟩ := key _ hc
  obtain ⟨m3,m4⟩ := key _ hc'
  have m5 : |‖point R (z - (corner R u + t))‖⁻¹ - ‖point R (z - corner R u)‖⁻¹| ≤ ε / 4 := by
    rw [point_sub,point_sub]
    refine (inv_norm_sub (norm_pos_iff.mp (hγ.trans_le m4)) (norm_pos_iff.mp (hγ.trans_le m2))).trans
      (le_trans ?_ k2)
    rw [sub_sub_sub_cancel_left]
    have h9 : ‖point R (corner R u) - point R (corner R u + t)‖ ≤ 2 * (D / R) := by
      have := norm_sub_le (point R (corner R u) - u) (point R (corner R u + t) - u)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    gcongr
  have m6 : potential i j ν (hop u t R) z =
      charge i j 1 ν (z - (corner R u + t)) - charge i j 1 ν (z - corner R u) := by
    rw [potential,hop,Finsupp.sum_sub_index (by intros; ring),Finsupp.sum_single_index (by ring),
      Finsupp.sum_single_index (by ring),one_mul,one_mul]
  rw [m6]
  set g := axial i j ν R
  have m7 : |charge i j 1 ν (z - (corner R u + t)) / g - charge i j 1 ν (z - corner R u) / g| ≤ ε := by
    rw [abs_le] at m1 m3 m5 ⊢
    constructor <;> linarith [m1.1,m1.2,m3.1,m3.2,m5.1,m5.2]
  rwa [← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha] at m7

theorem site_move (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) (u : Space)
    (a : Fin 3) (t : Site) (n : ℕ) {κ Λ D γ η : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ (s : Bool) (W : List Atom), W.length ≤ n → Spread κ Λ D R W →
      (∀ e ∈ W, ∀ x ∈ e.region, γ * R ≤ |x a - u a * R|) →
        |mean i j ν R (.site s (corner R u + t) :: W) - mean i j ν R (.site s (corner R u) :: W)| ≤ η := by
  obtain ⟨b,hba⟩ : ∃ b : Fin 3, b ≠ a := exists_ne a
  let T := 2 + 2 * ‖t‖
  have hT : 0 < T := by positivity
  have h1 : ∀ᶠ R : ℕ in atTop, T / (γ / 2) ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h3 := wave_quiet h hij (slab_word (hf.bounded h hij) (hf.slab h hij))
    (v := hop u t) (a := a) (b := b) (c := u a) (d := u b + γ / 2) (δ := γ / 2)
    (D := ‖u‖ + γ / 2) (B := 2) hba.symm (by positivity) (by
      filter_upwards [h1,eventually_ge_atTop 1] with R hR hR1
      have hR' : (0:ℝ) < R := by exact_mod_cast hR1
      refine ⟨hop_weight u t R,fun x hx => ?_⟩
      have h4 : ‖point R x - u‖ ≤ γ / 2 := (hop_point hR1 hx).trans (by
        rw [div_le_iff₀ (by positivity)] at hR
        rw [div_le_iff₀ hR']
        linarith)
      have h5 := site_coord hR1 h4
      refine ⟨site_norm hR1 (by linarith [norm_le_norm_sub_add (point R x) u]),h5 a,?_⟩
      linarith [(abs_le.mp (h5 b)).2])
    (fun Λ η hη => potential_hop h hij hf.newton t (by linarith) Λ hη)
    n (κ := min κ (γ / 2)) (Λ := Λ) (C := D) (by positivity) (min_le_right _ _) hη
  filter_upwards [h3] with R h4 s W hn hS hW
  have h5 := h4 s W hn (hS.mono (min_le_left _ _) le_rfl) fun e he x hx => by
    have := hW e he x hx
    linarith
  have h6 : mean i j ν R (.site s (corner R u + t) :: W) - mean i j ν R (.site s (corner R u) :: W) =
      mean i j ν R (.wave s (hop u t R) :: W) := mean_wave_sub [] W s _ _
  rw [h6]
  exact h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
