module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split the half meridian at a disk that reflection in the
equator sends to the half plane to the right of two. This allows
both halves to be read using only bounded transverse frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep

open Real Set Metric
open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped ENNReal

def innerDisk := ball (1:ℂ) 1

def region (W B : Set ℂ) (t : ℝ) :=
  (roof ∩ W) ∩ (bottom ∪ (B ∩ {z : ℂ | t < z.re}))

def Range (B : Set ℂ) := B = innerDisk ∨ B = univ

variable {z : ℂ} {t a e : ℝ} {W B : Set ℂ}

theorem disk_iff : z ∈ innerDisk ↔ 2 < (J z).re := by
  by_cases hz : z = 0
  · norm_num [hz,innerDisk,J_zero]
  have hi : ‖z-1‖^2 = ‖z‖^2-2*z.re+1 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    ring
  rw [innerDisk,mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,hi,
    J_re,lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem Range.opened (h : Range B) : IsOpen B := by
  rcases h with rfl|rfl
  · exact isOpen_ball
  exact isOpen_univ

theorem Range.contains (h : Range B) : innerDisk ⊆ B := by
  rcases h with rfl|rfl
  · exact Subset.rfl
  exact subset_univ _

theorem Range.window (h : Range B) (ha : 24*a ≤ t) (ht' : t+24*a ≤ 2) :
    ball (t:ℂ) (24*a) ⊆ B := by
  refine Subset.trans ?_ h.contains
  intro z hz
  have hd : dist (t:ℂ) (1:ℂ) ≤ 1-24*a := by
    rw [dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [ht']⟩
  exact mem_ball.mpr ((dist_triangle _ (t:ℂ) _).trans_lt
    (by linarith only [hd,mem_ball.mp hz]))

theorem region_open (h : Range B) (hw : IsOpen W) (t : ℝ) : IsOpen (region W B t) :=
  (roof_open.inter hw).inter (bottom_open.union
    (h.opened.inter (isOpen_lt continuous_const Complex.continuous_re)))

theorem region_sub (W B : Set ℂ) (t : ℝ) : region W B t ⊆ roof ∩ W := inter_subset_left

theorem anti (W B : Set ℂ) : Antitone (region W B) :=
  fun _ _ h => inter_subset_inter_right _ (union_subset_union Subset.rfl
    (inter_subset_inter_right _ (fun _ hz => lt_of_le_of_lt h hz)))

theorem forward (hz : z ∈ roof) (hn : z ∉ bottom) : 0 < z.re := by
  have ho : z ∉ Pivot.swing bottom 0 := by rwa [Pivot.swing_zero]
  exact lt_of_not_ge fun hh => ho ((bottom_shallow (‖z‖+1)).left
    (by linarith) ⟨le_rfl,by norm_num⟩ turn_short turn_short.1 hh hz)

theorem starts (W : Set ℂ) : region W innerDisk 2 = (bottom ∩ W) ∩ roof := by
  ext z
  constructor
  · rintro ⟨⟨hz,hw⟩,h|⟨hB,he⟩⟩
    · exact ⟨⟨h,hw⟩,hz⟩
    have ht : ‖z-1‖ < 1 := mem_ball_iff_norm.mp hB
    have h := Complex.re_le_norm (z-1)
    rw [Complex.sub_re,Complex.one_re] at h
    exact False.elim (by linarith only [h,ht,show 2 < z.re from he])
  exact fun h => ⟨⟨h.2,h.1.2⟩,.inl h.1.1⟩

theorem finishes (W : Set ℂ) : region W univ 0 = roof ∩ W := by
  refine Subset.antisymm inter_subset_left ?_
  intro z hz
  by_cases h : z ∈ bottom
  · exact ⟨hz,.inl h⟩
  exact ⟨hz,.inr ⟨trivial,forward hz.1 h⟩⟩

theorem halfway (hw : ∀ z, J z ∈ W ↔ z ∈ W) :
    J '' region W innerDisk 0 = region W univ 2 := by
  rw [J_image]
  ext z
  simp only [region,mem_preimage,mem_inter_iff,mem_union,mem_ofPred_eq,mem_univ,
    true_and,J_bottom,J_roof,hw,disk_iff,J_twice]
  constructor
  · rintro ⟨h,hb|hb⟩
    · exact ⟨h,.inl hb⟩
    exact ⟨h,.inr hb.1⟩
  rintro ⟨h,hb|hb⟩
  · exact ⟨h,.inl hb⟩
  refine ⟨h,.inr ⟨hb,?_⟩⟩
  have hz : z ≠ 0 := fun he => by norm_num [he] at hb
  rw [J_re]
  exact div_pos (by linarith only [hb]) (by positivity)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {Z : VonNeumannAlgebra H}

local notation "𝓜" => planeNet G.net

theorem bottom_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) :
    Seam 𝓜 (frontier bottom) := by
  rw [bottom_arc]
  exact (Pivot.axis 0).score_rim m hr 0 0

theorem roof_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) :
    Seam 𝓜 (frontier roof) := by
  rw [roof_arc]
  exact (Pivot.axis turn).score_rim m hr 0 0

theorem region_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (h : Range B)
    (hw : Seam 𝓜 (frontier W)) (t : ℝ) : Seam 𝓜 (frontier (region W B t)) := by
  have hB : Seam 𝓜 (frontier B) := by
    rcases h with rfl|rfl
    · exact Refined.Cell.disk m 1 one_pos
    rw [frontier_univ]
    exact Seam.empty _
  refine rim_inter m (rim_inter m (roof_rim m hr) hw)
    (rim_union m (bottom_rim m hr) (rim_inter m hB ?_))
  exact (Biarc.line_re m hr t).mono m (fun _ hz =>
    Eq.symm (frontier_lt_subset_eq continuous_const Complex.continuous_re hz)) isClosed_frontier

structure Window (G : Ground H) (W : Set ℂ) (Z : VonNeumannAlgebra H) (ε : ℝ) : Prop where
  size : ε ∈ Ioc 0 (1/10^8)
  opened : IsOpen W
  rim : Seam (planeNet G.net) (frontier W)
  invariant : ∀ z, J z ∈ W ↔ z ∈ W
  room : ∀ t ∈ Ioc (0:ℝ) 2, ball (t:ℂ) (t/100) ⊆ W
  origin : ball 0 ε ⊆ W
  far : Apart (planeNet G.net (roof ∩ W)) Z
  frame : ∀ t ∈ Ioc (0:ℝ) 2, Apart Z (planeNet G.net (ball (t:ℂ) (t/100)))
  last : Apart Z (planeNet G.net (ball 0 ε))
  fixed : ∀ u : Motion H, Exchanges G u → conjugate u Z = Z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep
end
