module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Fine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A single finite cover works, after rescaling, for every
cut of diameter at most forty mesh widths. Keep the centers
fixed while choosing each radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece

open Set Metric Clearance
open scoped Topology Classical

variable {s R : ℝ} {i j : ℂ × ℝ} {K J L : Finset (ℂ × ℝ)} {n m : ℕ}
    {P : Finset ℂ} {p z : ℂ} {N S T : Set ℂ}

open Filter

def Cover (P : Finset ℂ) : Prop :=
  ball (0:ℂ) 41 ⊆ ⋃ z ∈ P, ball z (1/64)

theorem cover : ∃ P : Finset ℂ, Cover P := by
  obtain ⟨D,hD,hd⟩ := Cell.covering (A := ball (0:ℂ) 41) isBounded_ball
    (show (0:ℝ) < 1/32 by norm_num)
  refine ⟨hD.toFinset,?_⟩
  simpa only [Cover,Set.Finite.mem_toFinset,show (1:ℝ)/32/2 = 1/64 by norm_num] using hd

theorem Pads.cover (h : Pads p s P J) (hp : Cover P) (hs : 0 < s)
    (hz : dist z p ≤ 40*s) : ∃ i ∈ J, z ∈ ball i.1 i.2 := by
  let x := s⁻¹ • (z-p)
  have he : p + s • x = z := by rw [show x = s⁻¹ • (z-p) from rfl,smul_inv_smul₀ hs.ne',add_sub_cancel]
  have hh : x ∈ ball (0:ℂ) 41 := by
    rw [mem_ball_zero_iff,show x = s⁻¹ • (z-p) from rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le),← dist_eq_norm,inv_mul_eq_div,div_lt_iff₀ hs]
    linarith only [hz,hs]
  obtain ⟨v,hv,hv'⟩ := mem_iUnion₂.mp (hp hh)
  obtain ⟨i,hi,hc⟩ := h.placed v hv
  refine ⟨i,hi,mem_ball.mpr ?_⟩
  rw [hc,center,← he,dist_add_left,dist_smul₀,Real.norm_of_nonneg hs.le]
  linarith only [mul_lt_mul_of_pos_left (mem_ball.mp hv') hs,(h.size i hi).1]

theorem fine (m : ℕ) (hR : 1 ≤ R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Fine s (width m) R ∧ s^4 ≤ width m*(s/8) := by
  have h : Continuous (fun s : ℝ => 8*s^3) := by fun_prop
  filter_upwards [eventually_fine m hR,h.continuousWithinAt.tendsto.eventually_lt_const
    (show 8*(0:ℝ)^3 < width m by simpa using width_pos m)] with s f he
  exact ⟨f,by linarith only [mul_le_mul_of_nonneg_right he.le f.pos.le]⟩

def Edge (K : Finset (ℂ × ℝ)) (N : Set ℂ) : Prop :=
  frontier N ⊆ ⋃ i ∈ K, sphere i.1 i.2

theorem Edge.mono (h : Edge K N) (k : K ⊆ L) : Edge L N :=
  by
    intro z hz
    obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (h hz)
    exact mem_iUnion₂.mpr ⟨i,k hi,hh⟩

theorem Edge.union (h : Edge K N) (k : Edge K S) : Edge K (N ∪ S) :=
  (frontier_union_subset N S).trans
    (union_subset (inter_subset_left.trans h) (inter_subset_right.trans k))

theorem Edge.inter (h : Edge K N) (k : Edge K S) : Edge K (N ∩ S) :=
  (frontier_inter_subset N S).trans
    (union_subset (inter_subset_left.trans h) (inter_subset_right.trans k))

theorem Edge.outside (h : Edge K N) : Edge K (closure N)ᶜ := by
  unfold Edge
  rw [frontier_compl]
  exact frontier_closure_subset.trans h

theorem edge (hi : i ∈ K) : Edge K (ball i.1 i.2) :=
  fun _ hz => mem_iUnion₂.mpr ⟨i,hi,frontier_ball_subset_sphere hz⟩

theorem Edge.circles (h : Edge K N) (k : Family K s R n) (hs : 0 < s) :
    Transverse.Circles (frontier N) :=
  ⟨K,fun i hi => (pow_pos hs 4).trans_le (k.lower i hi),h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece
