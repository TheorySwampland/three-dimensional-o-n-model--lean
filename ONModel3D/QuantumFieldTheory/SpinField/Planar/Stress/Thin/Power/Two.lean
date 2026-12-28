module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Iterate

/-! # Two power gains at separated endpoints -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open StatisticalMechanics PhaseDiagram

variable {b s t r : ℕ} {c d : Site} {Ω S T : Finset Site} {σ : ℝ}

/-- Choose an integral separator at comparable distance from the two ends. -/
private theorem bracket {D : ℝ} (hD : 8 ≤ D) :
    ∃ r : ℕ, 4 * (r:ℝ) ≤ D ∧ D ≤ 8 * r := by
  refine ⟨⌊D/4⌋₊,?_,?_⟩
  · linarith only [Nat.floor_le (by linarith : 0 ≤ D/4)]
  · linarith only [hD,Nat.lt_floor_add_one (D/4)]

private theorem near (h : S ⊆ move c (box s)) (x : Site) (hx : x ∈ S) :
    ‖x-c‖ ≤ (s:ℝ) := Critical.mem_box_norm.mp (mem_move_iff.mp (h hx))

private theorem far (hr : 4*(r:ℝ) ≤ dist c d) (ht : t < r)
    (hT : T ⊆ move d (box t)) (x : Site) (hx : x ∈ T) : (r:ℝ) < ‖x-c‖ := by
  have hh := dist_triangle c x d
  rw [dist_comm c x,dist_eq_norm x c,dist_eq_norm x d] at hh
  linarith only [hh,near hT x hx,hr,(Nat.cast_lt.mpr ht : (t:ℝ) < r),Nat.cast_nonneg (α := ℝ) r]

private theorem opposite (hr : 4*(r:ℝ) ≤ dist c d) (hs : s < r)
    (hS : S ⊆ move c (box s)) (x : Site) (hx : x ∈ S ∪ shell c r) : (r:ℝ) ≤ ‖x-d‖ := by
  have ht : ‖x-c‖ ≤ (r:ℝ) := by
    rcases Finset.mem_union.mp hx with h | h
    · exact (near hS x h).trans (Nat.cast_le.mpr hs.le)
    · exact (shell_norm h).le
  have hh := dist_triangle c x d
  rw [dist_comm c x,dist_eq_norm x c,dist_eq_norm x d] at hh
  linarith only [hh,hr,ht,Nat.cast_nonneg (α := ℝ) r]

private theorem ratio {z D r : ℝ} (hz : 0 ≤ z) (hD : 0 < D) (hr : D ≤ 8*r) (hσ : 0 ≤ σ)
    (b : ℕ) : (2*b:ℝ) * (z/r)^σ ≤ (2*b*8^σ) * (z/D)^σ := by
  have hr' : 0 < r := by linarith
  rw [mul_assoc (2*(b:ℝ)),← Real.mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hσ) (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ hr' hD]
  nlinarith only [mul_le_mul_of_nonneg_left hr hz]

theorem Decay.two (h : Decay b σ) (hb : 16 ≤ b) (hσ : 1/2 < σ) :
    PowerCross σ (4 * (2*b*8^σ : ℝ)^2) (8*b) := by
  intro s t hs ht c d hD Ω S T hS hT
  have hb' : (16:ℝ) ≤ b := by exact_mod_cast hb
  have hS' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (8:ℝ) * b * s ≤ dist c d :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hD
  have h2 : (8:ℝ) * b * t ≤ dist c d :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hD
  have h8 : 8 ≤ dist c d := by
    nlinarith only [h1,hb',mul_le_mul_of_nonneg_left hS' (Nat.cast_nonneg (α := ℝ) b)]
  have hpos : 0 < dist c d := by linarith
  obtain ⟨r,hr,hr'⟩ := bracket h8
  have h3 : b*s ≤ r := by exact_mod_cast (show (b:ℝ)*s ≤ r by linarith)
  have h4 : b*t ≤ r := by exact_mod_cast (show (b:ℝ)*t ≤ r by linarith)
  have hs' : s < r :=
    (lt_mul_of_one_lt_left (by omega : 0 < s) (by omega : 1 < b)).trans_le h3
  have ht' : t < r :=
    (lt_mul_of_one_lt_left (by omega : 0 < t) (by omega : 1 < b)).trans_le h4
  have hd := far hr ht' hT
  have hd' (x : Site) (hx : x ∈ T) := (hd x hx).le
  have hu := (h s r hs h3 c Ω S T (near hS) hd').1
  have hv := (h s r hs h3 c Ω S (T ∪ shell c r) (near hS) fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hd' x hx
    · exact (shell_norm hx).ge).2
  have he := opposite hr hs' hS
  have hw := (h t r ht h4 d Ω T (S ∪ shell c r) (near hT) he).2
  have hi := wire_series_of_gap (Ω := Ω) hs' (near hS) hd
  rw [wire_comm Ω (near_disjoint ht' (near hT) he).symm] at hi

  have hσ' : 0 ≤ σ := by linarith
  have hleft := hv.trans (ratio (Nat.cast_nonneg _) hpos hr' hσ' b)
  have hright := hw.trans (ratio (Nat.cast_nonneg _) hpos hr' hσ' b)
  have hpair := hi.trans (mul_le_mul hleft hright (wire_nonneg _ _ _) (by positivity))
  have hfinal := cross_of_wire (near_disjoint hs' (near hS) hd') hu hpair
  convert hfinal using 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
