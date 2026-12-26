module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Mean

/-! The mean cost of positions which could already have been read in
earlier rounds is bounded by the effective intensity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Moderate.Variance (Tame)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R)

def hit : Table T R N := fun i ω σ =>
  if P.bit ω (P.atSite j i) then entrance hab H P j i ω σ else 0

def cover : Table T R N := fun i ω σ =>
  ∑ r ∈ Finset.Iic j, hit hab H P r i ω σ

theorem hit_nonneg (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    0 ≤ hit hab H P j i ω σ := by
  unfold hit entrance
  split_ifs <;> norm_num

theorem cover_nonneg (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    0 ≤ cover hab H P j i ω σ :=
  Finset.sum_nonneg fun r _ => hit_nonneg hab H P r i ω σ

theorem one_le_cover {i : T} {ω : Tape T R} {σ : Vertex T → Spin N}
    (hi : Sum.inr i ∈ pre hab H P ω (P.atSite j i) σ) :
    1 ≤ cover hab H P j i ω σ := by
  obtain ⟨l, hl, hi, ha, hb⟩ := (mem_read hab H P ω σ _ _).mp hi
  have he : P.atSite (stage l) i = l := by rw [Sum.inr_injective hi, Plan.atSite_site]
  have hd : stage l ∈ Finset.Iic j := Finset.mem_Iic.mpr (stage_le hl)
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => hit hab H P r i ω σ)
    (fun r _ => hit_nonneg hab H P r i ω σ) hd)
  simp only [hit, he, hb, ite_true, le_refl, entrance, (accept_iff hab H P ω σ l).mp ha |>.1]

variable (hH : Continuous H)
include hH

theorem tame_hit (i : T) (ω : Tape T R) : Tame (hit hab H P j i ω) := by
  unfold hit
  split
  · exact tame_weight (Stage.entry_weight hab hH P j) _ _
  · exact Variance.tame_const _

theorem tame_cover (i : T) (ω : Tape T R) : Tame (cover hab H P j i ω) :=
  Precise.tame_sum _ fun r => tame_hit hab H P r hH i ω

theorem avg_hit : avg H P (hit hab H P j) = P.p j * avg H P (entrance hab H P j) := by
  unfold avg
  rw [mul_left_comm (P.p j), Finset.mul_sum _ _ (P.p j)]
  refine congrArg ((Fintype.card T : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have he := sum_pathMass_bit P (P.atSite j i)
    (fun ω => mean H (entrance hab H P j i ω)) (by
      intro ω ω' hw
      apply congrArg (mean H)
      funext σ
      simp only [entrance, (earlier hab H P ω σ ω' σ (P.atSite j i) hw (fun _ _ => rfl)).2.1])
  rw [stage_atSite] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun ω _ => congrArg (pathMass P.p ω * ·) ?_
  unfold hit
  split
  · rfl
  · exact LayerBridge.Capacity.mean_const hH 0

theorem avg_cover_le [Nonempty T] (hp : P.Valid) :
    avg H P (cover hab H P j) ≤ intensity hab H P j := by
  have he : avg H P (cover hab H P j) = ∑ r ∈ Finset.Iic j, avg H P (hit hab H P r) := by
    unfold avg cover
    simp only [Precise.mean_sum hH _ (fun r => tame_hit hab H P r hH _ _), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [he]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [avg_hit hab H P r hH]
  exact mul_le_mul_of_nonneg_left (avg_le_root (Stage.entry_weight hab hH P r) hH hp)
    (hp.1 r).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
