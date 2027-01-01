module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Stride
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Sweep

@[expose] public section
noncomputable section

/-! A coefficient for each lag determines a single coefficient
with values in bounded sequences. The common bound on operator
norms may depend on the degree. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Seq

open scoped Classical

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} {C : ℝ}

omit [NormedSpace ℝ E] in
theorem norm_le {z : Seq E} (hC : 0 ≤ C) (h : ∀ i, ‖z i‖ ≤ C) : ‖z‖ ≤ C := by
  change ‖(show BoundedContinuousFunction ℕ E from z)‖ ≤ C
  exact (BoundedContinuousFunction.norm_le hC).mpr h

theorem assemble (p : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) E)
    (h : ∀ i, ‖p i‖ ≤ C) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) (Seq E),
      ∀ x i, A x i = p i x := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  have hx (x : Fin n → X) (i : ℕ) : ‖p i x‖ ≤ C * ∏ j, ‖x j‖ :=
    ((p i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (h i) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  let q : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => X) (Seq E) :=
    { toFun := fun x => Seq.of (fun i => p i x) _ (hx x)
      map_update_add' := fun x j a b => Seq.ext fun i => (p i).map_update_add x j a b
      map_update_smul' := fun x j c a => Seq.ext fun i => (p i).map_update_smul x j c a }
  have hq (x : Fin n → X) : ‖q x‖ ≤ C * ∏ j, ‖x j‖ :=
    norm_le (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (hx x)
  exact ⟨q.mkContinuous C hq,fun _ _ => rfl⟩

theorem assemble_bound {A : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) (Seq E)}
    (hC : 0 ≤ C) (h : ∀ x i, ‖A x i‖ ≤ C * ∏ j, ‖x j‖) :
    ‖A‖ ≤ C :=
  ContinuousMultilinearMap.opNorm_le_bound hC fun x => norm_le
    (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (h x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Seq

/-! The unit lag and a whole block act on the very same
discounts. A factor of two is applied only when the unit lag
crosses the end of a full block. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology

def discount (k i : ℕ) : ℝ := (1/2:ℝ)^(i/k)

theorem discount_pos (k i : ℕ) : 0 < discount k i :=
  pow_pos (half_pos one_pos) _

theorem gain_discount {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    gain (i%k+1) k * discount k (i+1) = discount k i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have he : k+1 ∣ i+1 ↔ i%(k+1) + 1 = k+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.succ_mod_succ_eq_zero_iff]
    omega
  unfold gain discount
  by_cases h : (k+1) ∣ i+1
  · rw [ite_eq_left (he.mp h),Nat.succ_div_of_dvd h,pow_succ]
    ring
  · rw [ite_eq_right (mt he.mpr h),Nat.succ_div_of_not_dvd h,one_mul]

theorem block_discount {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    gain k k * discount k (i*k+k) = (1/2:ℝ)^i := by
  have hp := Nat.pos_of_ne_zero hk
  rw [gain,ite_eq_left rfl,discount,Nat.add_div_right _ hp,Nat.mul_div_cancel _ hp,pow_succ]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Put all delayed insertion columns in one family of series.
At a fixed visit the bound on the lag is allowed to depend on
the visit. Uniform bounds are needed only along the filter. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

def Packed (k : ℕ) (V : ℕ → Family ℕ X (Flow.Column X K))
    (S : Family ℕ X (Flow.Seq (Flow.Column X K))) : Prop :=
  ∀ s n x i, S s n x i = discount k i • V i s n x

theorem pack_series (k : ℕ)
    (h : ∀ s n, ∃ C, ∀ i, discount k i * ‖V i s n‖ ≤ C) :
    ∃ S, Packed k V S := by
  have hex (s n : ℕ) :
      ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) (Flow.Seq (Flow.Column X K)),
        ∀ x i, A x i = discount k i • V i s n x := by
    obtain ⟨C,hC⟩ := h s n
    apply Flow.Seq.assemble (fun i => discount k i • V i s n) (C := C)
    intro i
    exact (norm_smul_of_nonneg (discount_pos k i).le (V i s n)).trans_le (hC i)
  choose A hA using hex
  exact ⟨A,hA⟩

theorem Packed.bounded (he : Packed k V S)
    (h : ∀ n, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i, discount k i * ‖V i s n‖ ≤ C) :
    BoundedCoeff l S := by
  intro n
  obtain ⟨C,hC,hb⟩ := h n
  refine IsBigO.of_bound C ?_
  filter_upwards [hb] with s hs
  rw [norm_one,mul_one]
  refine Flow.Seq.assemble_bound hC fun x i => ?_
  rw [he s n x i]
  refine (norm_smul_of_nonneg (discount_pos k i).le (V i s n x)).trans_le ?_
  refine (mul_le_mul_of_nonneg_left ((V i s n).le_opNorm x) (discount_pos k i).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs i) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem Packed.next (he : Packed k V S) :
    Packed k (fun i s => V i (s+1)) (fun s => S (s+1)) :=
  fun s => he (s+1)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! The current column, the one-step lag and all the full block
lags are projections of a single family. The block lag starts at
one whole period, as required by the renewal sum. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

theorem Packed.initial (he : Packed k V S) : current S = V 0 := by
  funext s n
  ext1 x
  change S s n x 0 = _
  rw [he s n x 0,discount,Nat.zero_div,pow_zero,one_smul]

theorem Packed.lag (he : Packed k V S) (hk : k ≠ 0) :
    Packed k (fun i => V (i+1)) (Move.read (advance k) S) := by
  intro s n x i
  change advance k (S s n x) i = _
  rw [advance_apply,he s n x (i+1),smul_smul,gain_discount hk]

theorem Packed.arm (he : Packed k V S) (hk : k ≠ 0)
    (s n : ℕ) (x : Fin n → X) (i : ℕ) :
    track k S 0 s n x i = (1/2:ℝ)^i • V (i*k+k) s n x := by
  change stride k (k-0) (S s n x) i = _
  rw [Nat.sub_zero,stride_apply,he s n x (i*k+k),smul_smul,block_discount hk]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
