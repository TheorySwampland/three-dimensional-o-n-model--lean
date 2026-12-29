module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Cost
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width

/-! Fit the four-hole normalization to the integer defect layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect.Tax

open Filter StatisticalMechanics UniqueCFT.Entropy

/-- The exterior width in one cell of the four-hole board. -/
def side (g : Layout) : ℕ+ :=
  ⟨max 1 (g.s.val-g.d.val), lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)⟩

/-- The exterior height in one cell of the four-hole board. -/
def top (g : Layout) : ℕ+ :=
  ⟨max 1 (g.s.val-g.u.val), lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)⟩

/-- The time period of one copy in the four-hole normalization. -/
def time (g : Layout) : ℕ+ :=
  ⟨max 1 (4*g.L), lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)⟩

structure Geometry (g : Layout) (C : ℕ) : Prop where
  d_min : 2*g.R.val ≤ g.d.val
  side_min : 2*g.R.val ≤ (side g).val
  short_min : g.R.val ≤ g.b₀.val
  u_min : g.R.val ≤ g.u.val
  top_min : g.R.val ≤ (top g).val
  time_min : g.R.val ≤ (time g).val
  d_max : g.d.val ≤ C*g.R.val
  side_max : (side g).val ≤ C*g.R.val
  short_max : g.b₀.val ≤ C*g.R.val
  u_max : g.u.val ≤ C*g.R.val
  top_max : (top g).val ≤ C*g.R.val
  time_max : (time g).val ≤ C*g.R.val
  d_alignment : 8 ∣ g.d.val
  side_alignment : 8 ∣ (side g).val
  short_alignment : 8 ∣ g.b₀.val
  short_u : g.b₀.val ≤ g.u.val
  short_top : g.b₀.val ≤ (top g).val
  repeats : 2 ≤ g.q₁
  active : g.b = g.q₁*g.d.val-g.gap
  gap_odd : Odd g.gap
  period : (time g).val = 2*g.b+2*g.gap
  seam_room : 2*g.R.val ≤ g.d.val-g.gap-1
  active_min : g.R.val ≤ g.b
  gap_min : g.R.val ≤ g.gap
  time_eq : (time g).val = 4*g.L
  width_eq : g.d.val+(side g).val = g.s.val
  height_eq : g.u.val+(top g).val = g.s.val
  stretch_eq : g.u.val-g.b₀.val = g.h+1

variable {g : Layout} {J s₀ C M m : ℕ} {K : ℕ → ℝ} {r : ℝ} {B E : Finset Sweep.Site}

theorem geometry (fit : g.Fits J K s₀ C M r m B E) : Geometry g C := by
  have hR := g.R.pos
  have hL : 0 < g.L := Nat.zero_lt_of_lt fit.depth_room
  have hside := fit.width_outer
  have htop := fit.width_top
  have hs : (side g).val = g.s.val-g.d.val := by
    change max 1 (g.s.val-g.d.val) = _
    omega
  have hv : (top g).val = g.s.val-g.u.val := by
    change max 1 (g.s.val-g.u.val) = _
    omega
  have ht : (time g).val = 4*g.L := by
    change max 1 (4*g.L) = _
    omega
  have hTd := fit.geometry.x_period
  rw [Nat.mul_assoc] at hTd
  have hqd : g.q₁*g.d.val = 2*g.L := by
    have ht₀ := fit.period
    omega
  have hq := fit.x_repeats
  have hdu : g.d.val ≤ 2*g.L := hqd ▸ Nat.le_mul_of_pos_left _ (by omega : 0 < g.q₁)
  have hgap := fit.width_gap
  have hfill := fit.time_split
  have hsplit := fit.height_split
  have hshort := fit.short_fit
  have hRshort := fit.width_short
  have hboard := fit.board_scale
  have htime := fit.time_scale
  have ht₀ := fit.period
  refine
    { d_min := fit.width_x
      side_min := by rw [hs]; exact hside
      short_min := fit.width_short
      u_min := by omega
      top_min := by rw [hv]; exact htop
      time_min := by omega
      d_max := by omega
      side_max := by omega
      short_max := by omega
      u_max := by omega
      top_max := by omega
      time_max := by omega
      d_alignment := fit.x_alignment
      side_alignment := ?_
      short_alignment := fit.short_alignment
      short_u := by omega
      short_top := by omega
      repeats := by omega
      active := by omega
      gap_odd := ⟨g.k,fit.gap_odd⟩
      period := by omega
      seam_room := fit.width_gap
      active_min := by omega
      gap_min := fit.width_seam
      time_eq := ht
      width_eq := by omega
      height_eq := by omega
      stretch_eq := by omega }
  rw [hs]
  exact Nat.dvd_sub fit.board_alignment fit.x_alignment

/-- Convert an eventual statement along the even widths into a lower bound on the fitted width. -/
theorem eventually_width {Q : ℕ+ → Prop} (hQ : ∀ᶠ R in Cylinder.Shape.widths, Q R) :
    ∃ M : ℕ, ∀ R : ℕ+, Even R.val → M ≤ R.val → Q R := by
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (Cylinder.Shape.eventually_width.mp hQ)
  exact ⟨R₀.val,fun R he hR => hR₀ R hR he⟩

/-- Rewrite the four-hole budget with the bulk terms used in the normalized trial. -/
theorem close (fit : g.Fits J K s₀ C M r m B E) {K₀ W Z₄ P ε : ℝ}
    (hK : K₀ ≤ K g.q₁)
    (h : (W^4*Z₄)*Real.exp (8*(g.d.val:ℝ)*(g.u.val-g.b₀.val)*(time g).val*P) ≤
      Real.exp (2*(2*(g.d.val:ℝ)+2*(side g).val)*(2*(g.u.val:ℝ)+2*(top g).val)*
        (time g).val*P + K₀*((g.b₀.val:ℝ)+g.gap)+ε*g.R.val)) :
    (W^4*Z₄)*Real.exp (8*(g.d.val:ℝ)*((g.h:ℝ)+1)*(4*(g.L:ℝ))*P) ≤
      Real.exp (8*(g.s.val:ℝ)^2*(4*(g.L:ℝ))*P + K g.q₁*g.b₀.val +
        K g.q₁*g.gap+ε*g.R.val) := by
  have geom := geometry fit
  have hd : (g.d.val:ℝ)+(side g).val = g.s.val := by exact_mod_cast geom.width_eq
  have hu : (g.u.val:ℝ)+(top g).val = g.s.val := by exact_mod_cast geom.height_eq
  have ht : ((time g).val:ℝ) = 4*(g.L:ℝ) := by exact_mod_cast geom.time_eq
  have hb : (g.u.val:ℝ)-g.b₀.val = (g.h:ℝ)+1 := by
    have h' : (g.u.val:ℝ) = (g.h:ℝ)+1+g.b₀.val := by exact_mod_cast fit.height_split
    linarith only [h']
  have hbulk : 2*(2*(g.d.val:ℝ)+2*(side g).val)*(2*(g.u.val:ℝ)+2*(top g).val)*
      (time g).val*P = 8*(g.s.val:ℝ)^2*(4*(g.L:ℝ))*P := by
    rw [show 2*(g.d.val:ℝ)+2*(side g).val = 2*(g.s.val:ℝ) by linarith only [hd],
      show 2*(g.u.val:ℝ)+2*(top g).val = 2*(g.s.val:ℝ) by linarith only [hu], ht]
    ring
  have hfee := mul_le_mul_of_nonneg_right hK (show 0 ≤ (g.b₀.val:ℝ)+g.gap by positivity)
  rw [hbulk,hb,ht] at h
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [hfee]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect.Tax
