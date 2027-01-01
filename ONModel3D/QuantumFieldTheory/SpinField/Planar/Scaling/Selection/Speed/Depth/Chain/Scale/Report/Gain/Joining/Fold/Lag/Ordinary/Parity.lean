module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Pack
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two ordinary steps of discount are available in each adjacent pair of arms. One discounted factor pays for moving the operator, the other for moving the column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology Ring

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {k : ℕ} {v : Family ℕ X X} {P : Family ℕ X (Flow.Seq E)}

variable {r : ℕ} {D : ℕ → Family ℕ X E}

def side (k r : ℕ) : Flow.Seq E →L[ℝ] Flow.Seq E := stride (2*k) ((r+1)*k)

theorem side_index (k r j : ℕ) : j*(2*k) + (r+1)*k = (2*j+r)*k+k := by ring

theorem side_price (hk : k ≠ 0) (hr : r ≤ 1) (j : ℕ) :
    gain ((r+1)*k) (2*k) * discount (2*k) (j*(2*k)+(r+1)*k) = (1/2:ℝ)^j := by
  have h : k < 2*k := by omega
  rcases Nat.eq_zero_or_pos r with he|he
  · rw [he,Nat.zero_add,one_mul,gain,ite_eq_right h.ne,one_mul,discount]
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < 2*k),Nat.div_eq_of_lt h,Nat.zero_add]
  rw [show r = 1 by omega]
  exact block_discount (by omega) j

theorem Encodes.side (hp : Encodes (2*k) D P)
    (hk : k ≠ 0) (hr : r ≤ 1) (s n : ℕ) (x : Fin n → X) (j : ℕ) :
    Move.read (side k r) P s n x j = (1/2:ℝ)^j • D ((2*j+r)*k+k) s n x := by
  change stride (2*k) ((r+1)*k) (P s n x) j = _
  rw [stride_apply,hp s n x,smul_smul,side_price hk hr,side_index]

theorem side_modulo [CompleteSpace E] (hw : PositiveScale l w) (hk : k ≠ 0)
    (hs : Modulo l w v P (Move.read (advance (2*k)) P)) (hr : r ≤ 1) :
    Modulo l w v (Move.read (side k r) P) (Move.read copies (Move.read (Flow.Seq.eval 0) P)) :=
  settle hw (mul_ne_zero two_ne_zero hk) hs (Nat.mul_le_mul_right _ (by omega : r+1 ≤ 2))

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {c : ℝ}

def pairedLevel (m : ℕ → E →L[ℝ] K →L[ℝ] K) (r j : ℕ) :
    Flow.Seq E →L[ℝ] K →L[ℝ] K :=
  (1/2:ℝ)^r • (m (2*j+r)).comp (Flow.Seq.eval j)

theorem paired_bound (hm : ∀ j, ‖m j‖ ≤ (1/2:ℝ)^j * c) (r j : ℕ) :
    ‖pairedLevel m r j‖ ≤ (1/2:ℝ)^j * c := by
  have h₀ := (norm_nonneg (m 0)).trans (hm 0)
  rw [pow_zero,one_mul] at h₀
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [pairedLevel,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    norm_smul_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
  refine ((m (2*j+r)).le_of_opNorm_le (hm _) _).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : j ≤ 2*j+r)) h₀)
    (z.norm_apply j) (norm_nonneg _) (by positivity)

theorem paired_entry (m : ℕ → E →L[ℝ] K →L[ℝ] K) (r j : ℕ) (p : Flow.Seq E)
    (u : Flow.Seq (X →L[ℝ] K)) {A : E} {B : X →L[ℝ] K}
    (hp : p j = (1/2:ℝ)^j • A) (hu : u j = (1/2:ℝ)^j • B) :
    (pairedLevel m r j p).comp (u j) =
      (1/2:ℝ)^(2*j+r) • (m (2*j+r) A).comp B := by
  change ((1/2:ℝ)^r • m (2*j+r) (p j)).comp (u j) = _
  rw [hp,hu,map_smul,ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,smul_smul,smul_smul,← pow_add,← pow_add]
  congr 2
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
