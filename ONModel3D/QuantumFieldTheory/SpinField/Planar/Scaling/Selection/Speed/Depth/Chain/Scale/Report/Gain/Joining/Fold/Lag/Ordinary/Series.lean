module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Pair

/-! Sum each parity on its own bounded sequence. Both truncation errors have one half-weight of reserve independent of the number of retained arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology Ring

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {k : ℕ} {v : Family ℕ X X} {P : Family ℕ X (Flow.Seq E)}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {D : ℕ → Family ℕ X E} {U : ℕ → Family ℕ X (X →L[ℝ] K)}
    {S : Family ℕ X (Flow.Seq (X →L[ℝ] K))}
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {J : ℕ → ℕ} {r : ℕ}
    [CompleteSpace K] {c : ℝ}

variable (hm : ∀ j, ‖m j‖ ≤ (1/2:ℝ)^j*c)
    (hc : Summable (fun j : ℕ => (1/2:ℝ)^j*c))

def gather (p : Family ℕ X E) (s : Family ℕ X (Flow.Seq (X →L[ℝ] K))) :=
  Series.apply (Move.read (Flow.gather hm hc) p) s

theorem tail {p : Family ℕ X E} (hp : BoundedCoeff l p) (hs : BoundedCoeff l S)
    {N : ℕ} (hJ : (fun s => (1/2:ℝ)^(J s)) =O[l] fun s => w s ^ N) (n : ℕ) :
    (fun z : ℕ × X => gather hm hc p S z.1 n (fun _ => z.2) - arm_sum m p S J n z)
      =O[l ×ˢ ⊤] fun z => w z.1 ^ N * ‖z.2‖ ^ n := by
  simp only [gather,apply_diag,Meet.productTerm,Residue.coeffApply,arm_sum,← sum_sub_distrib]
  exact IsBigO.fun_sum (s := range (n+1)) (A := fun i (z : ℕ × X) =>
    let d := p z.1 i (fun _ => z.2)
    let v := S z.1 (n-i) (fun _ => z.2)
    Flow.gather hm hc d v - partial_arm m (J z.1) d v)
    fun i hi => arm_bound hm hc hp hs N hJ n i (Nat.le_of_lt_succ (mem_range.mp hi))

def pairSum (k : ℕ) (P : Family ℕ X (Flow.Seq E)) (S : Family ℕ X (Flow.Seq (X →L[ℝ] K))) :=
  gather (paired_bound hm 0) hc (Move.read (side k 0) P) (Move.read (side k 0) S) +
  gather (paired_bound hm 1) hc (Move.read (side k 1) P) (Move.read (side k 1) S)

theorem tail_pair (hk : k ≠ 0) (hp : Encodes (2*k) D P) (hs : Packed (2*k) U S)
    (hP : BoundedCoeff l P) (hS : BoundedCoeff l S)
    {N : ℕ} (hJ : (fun s => (1/2:ℝ)^(J s)) =O[l] fun s => w s ^ N) (n : ℕ) :
    (fun z : ℕ × X => pairSum hm hc k P S z.1 n (fun _ => z.2) -
      partialRow k m D U (fun s => 2*J s) n z)
      =O[l ×ˢ ⊤] fun z => w z.1 ^ N * ‖z.2‖ ^ n := by
  have h (r : ℕ) := tail (paired_bound hm r) hc (p := Move.read (side k r) P)
    (S := Move.read (side k r) S) (bounded_linear _ hP) (bounded_linear _ hS) hJ n
  refine ((h 0).add (h 1)).congr_left fun z => ?_
  rw [halves hk hp hs,pairSum,Pi.add_apply,FormalMultilinearSeries.add_apply,_root_.add_apply,
    add_sub_add_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
