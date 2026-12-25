module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Echo
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Slab

/-! An observable of labels near a point, whose reflected square in a plane beyond the point
vanishes on every axis, has a vanishing mean with every word apart from the point, item 3 of
the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le point_apply abs_apply_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε r κ Λ B : ℝ} {p : Space} {W : List Piece} {R n : ℕ}

theorem Spread.enlarge {V : List Atom} {κ' Λ' B' : ℝ} (h : Spread κ Λ B R V) (hκ : κ' ≤ κ)
    (hΛ : Λ ≤ Λ') (hB : B ≤ B') : Spread κ' Λ' B' R V :=
  ⟨fun a ha => ⟨((h.mono hκ hΛ).bounded a ha).1.trans hB,((h.mono hκ hΛ).bounded a ha).2⟩,
    (h.mono hκ hΛ).apart⟩

theorem corner_coord (hR : 1 ≤ R) (q : Space) (l : Fin 3) : |(corner R q l : ℝ) - q l * R| ≤ 2 := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h := (abs_apply_le _ l).trans (norm_corner_le hR q)
  rw [PiLp.sub_apply,point_apply,show (corner R q l : ℝ) / R - q l =
    ((corner R q l : ℝ) - q l * R) / R by field_simp,abs_div,Nat.abs_cast] at h
  exact (div_le_div_iff_of_pos_right hR').mp h

theorem site_coord (hR : 1 ≤ R) {x : Site} {s : ℝ} (h : ‖point R x - p‖ ≤ s) (l : Fin 3) :
    |(x l : ℝ) - p l * R| ≤ s * R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 := (abs_apply_le _ l).trans h
  rwa [PiLp.sub_apply,point_apply,show (x l : ℝ) / R - p l = ((x l : ℝ) - p l * R) / R by
    field_simp,abs_div,Nat.abs_cast,div_le_iff₀ hR'] at h1

theorem slab_free (hw : SlabWord i j ν) (hε : 0 < ε) (hr : 2 * ε ≤ r) (hW : Clear W)
    (hF : Free p r W) {T : ℕ → List (ℝ × List Atom)} (hκ : 0 < κ)
    (hT : ∀ᶠ R in atTop, (T R).length ≤ n ∧ ∀ t ∈ T R, |t.1| ≤ B ∧ t.2.length ≤ n ∧
      Spread κ Λ B R t.2 ∧ ∀ d ∈ t.2, ∀ x ∈ d.region, ‖point R x - p‖ ≤ 3 / 2 * ε)
    {q : Fin 3 → Space} (hq : ∀ b, p b + 4 * ε ≤ q b b)
    (he : ∀ b, Tendsto (fun R => echo ν (.axis b) (between b p (q b) R)
      (combination i j ν R (T R))) atTop (𝓝 0)) :
    Tendsto (fun R => (∫ σ, combination i j ν R (T R) σ *
      value i j ν R (W.map (Piece.atom R)) σ ∂ν.toMeasure).re) atTop (𝓝 0) := by
  obtain ⟨m,c,hc,-,a,ha⟩ := hF
  obtain ⟨b,hba⟩ : ∃ b : Fin 3, b ≠ a := exists_ne a
  obtain ⟨κ',Λ',B',hκ',h1⟩ := hW.spread
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  let L := max (max |Λ| |Λ'|) (|p a| + |p b| + |q b b| + 1)
  obtain ⟨ζ,R₀,hζ,h2⟩ := hw (max n W.length) (7 / 4 * ε) (min (min κ κ') (7 / 4 * ε)) L (max B B')
    (η / 2) (by positivity) (min_le_right _ _) (half_pos hη)
  have h3 : ∀ᶠ R : ℕ in atTop, 4 / ε ≤ (R:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.mp (((he b).eventually_lt_const hζ).and (h1.and (hT.and h3)))
  refine ⟨max (max R₀ R₁) 4,fun R hR => ?_⟩
  obtain ⟨h4,h5,⟨h6,h7⟩,h8⟩ := hR₁ R (((le_max_right _ _).trans (le_max_left _ _)).trans hR)
  have hR4 : 4 ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := by omega
  have hR' : (4:ℝ) ≤ R := by exact_mod_cast hR4
  have hR0 : (0:ℝ) < R := by linarith
  rw [div_le_iff₀ hε] at h8
  have h9 : 2 / (R:ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hR0]
    linarith
  have hΛL : Λ ≤ L := (le_abs_self Λ).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hΛL' : Λ' ≤ L := (le_abs_self Λ').trans ((le_max_right _ _).trans (le_max_left _ _))
  have hpL : |p a| + |p b| + |q b b| + 1 ≤ L := le_max_right _ _
  have hk1 := abs_le.mp (corner_coord hR1 p b)
  have hk2 := abs_le.mp (corner_coord hR1 (q b) b)
  have hqb := mul_le_mul_of_nonneg_right (hq b) hR0.le
  rw [Real.dist_eq,sub_zero]
  refine (h2 R (((le_max_left _ _).trans (le_max_left _ _)).trans hR) (T R)
    (W.map (Piece.atom R)) a b (p a) (between b p (q b) R) hba.symm (h6.trans (le_max_left _ _))
    (fun t ht => ?_) ?_ (by simp) (h5.enlarge ((min_le_left _ _).trans (min_le_right _ _)) hΛL'
      (le_max_right _ _)) (fun d hd x hx => ?_) ?_ (.inl fun t ht d hd x hx => ?_)
        h4.le).trans_lt (half_lt_self hη)
  · obtain ⟨h10,h11,h12,h13⟩ := h7 t ht
    refine ⟨h10.trans (le_max_left _ _),h11.trans (le_max_left _ _),
      h12.enlarge ((min_le_left _ _).trans (min_le_left _ _)) hΛL (le_max_left _ _),
        fun d hd x hx => (site_coord hR1 (h13 d hd x hx) a).trans
          (mul_le_mul_of_nonneg_right (by linarith) hR0.le)⟩
  · linarith [abs_nonneg (p b),abs_nonneg (q b b)]
  · obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
    obtain ⟨y,hy,h10⟩ := region_near hR1 hx
    obtain ⟨k,hk⟩ := hc.inside d' hd'
    have h11 := hk hy
    rw [mem_closedBall,dist_eq_norm] at h11
    have h12 := (abs_apply_le (y - c k) a).trans h11
    have h13 := (abs_apply_le (point R x - y) a).trans h10
    rw [PiLp.sub_apply] at h12 h13
    have h14 := abs_sub_le (p a) (point R x a) (c k a)
    have h15 := abs_sub_le (point R x a) (y a) (c k a)
    have h16 := ha k
    have h17 : |(x a : ℝ) - p a * R| = |p a - point R x a| * R := by
      rw [abs_sub_comm (p a),point_apply,show (x a : ℝ) - p a * R = ((x a : ℝ) / R - p a) * R by
        field_simp,abs_mul,Nat.abs_cast]
    rw [h17]
    exact mul_le_mul_of_nonneg_right (by linarith) hR0.le
  · have h10 : |p b * R| ≤ |p b| * R := by rw [abs_mul,Nat.abs_cast]
    have h11 : |q b b * R| ≤ |q b b| * R := by rw [abs_mul,Nat.abs_cast]
    have h12 := abs_le.mp h10
    have h13 := abs_le.mp h11
    have h14 : (|p b| + |q b b| + 1) * R ≤ L * R := by
      gcongr
      linarith [abs_nonneg (p a)]
    have h15 : 0 ≤ (|p b| + |q b b| + 1) * R := by positivity
    rw [between,Int.cast_add,abs_le]
    constructor <;> nlinarith
  · have h10 := (abs_le.mp (site_coord hR1 ((h7 t ht).2.2.2 d hd x hx) b)).2
    have h11 : (2:ℝ) * x b ≤ (between b p (q b) R : ℤ) := by
      rw [between,Int.cast_add]
      nlinarith
    exact_mod_cast h11

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
