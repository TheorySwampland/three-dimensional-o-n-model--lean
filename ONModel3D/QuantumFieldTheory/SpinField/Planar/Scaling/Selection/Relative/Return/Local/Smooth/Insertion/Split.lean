module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral

/-! Normalize the centered neutral insertion coherently at every depth. The sum
over one block returns the insertion of the preceding depth, and its difference
from the neutral label lies strictly above energy three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Letter.Packet.Field.Low (Outer)

variable {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

local notation "β" => ((width m:ℝ)^(3:ℝ))

theorem insertion_zero : constantCoeff.mapMatrix (1+w.increment) = 1 := by
  have h : constantCoeff.mapMatrix w.increment = 0 := by
    ext i j
    exact w.zero i j
  rw [map_add,map_one,h,add_zero]

/-- The formal inverse of the transfer of the centered insertions. -/
def insertionCorrection : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ) :=
  (inverse_of_constant (insertion_zero w)).choose

theorem insertion_mul : (1+w.increment)*insertionCorrection w = 1 :=
  (inverse_of_constant (insertion_zero w)).choose_spec.2.1

theorem insertion_correction_zero : constantCoeff.mapMatrix (insertionCorrection w) = 1 :=
  (inverse_of_constant (insertion_zero w)).choose_spec.2.2

def insertionScale (n : ℕ) (l j : Fin r) : MvPowerSeries (Fin r) ℝ :=
  C (β^n) * (insertionCorrection w ^ n) l j

/-- A combination of the given columns with the normalization of depth `n`. -/
def normalizedInsertion (x : Fin r → Test) (n : ℕ) (j : Fin r) : Test :=
  ∑ l, insertionScale w n l j • x l

def insertionInput (n : ℕ) (j : Fin r) : Test := normalizedInsertion w w.centered n j

def remainderInput (n : ℕ) (j : Fin r) : Test := normalizedInsertion w (insertionTail p w) n j

theorem insertion_apply (x : Fin r → Test) (n : ℕ) (j : Fin r) (J : Test →ₗ[R] R) :
    a.eval M (J (normalizedInsertion w x n j)) =
      ∑ l, a.eval M (insertionScale w n l j) * a.eval M (J (x l)) := by
  rw [normalizedInsertion,map_sum,map_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul,smul_eq_mul,map_mul]

private theorem scale_step (n : ℕ) (i j : Fin r) :
    ∑ l, insertionScale w (n+1) l j * (1+w.increment) i l = C β * insertionScale w n i j := by
  have h : ∑ l, (1+w.increment) i l * (insertionCorrection w^(n+1)) l j =
      (insertionCorrection w^n) i j := by
    rw [← Matrix.mul_apply,pow_succ',← mul_assoc,insertion_mul,one_mul]
  unfold insertionScale
  rw [← h,mul_sum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_succ',map_mul]
  ring

theorem insertion_motion (n : ℕ) (j : Fin r) (J : Test →ₗ[R] R) :
    a.eval M (J (posterior s (linear (Meet.Restart.Layer.block v.fixed v.homogeneous)
      (insertionInput w (n+1) j)))) = β • a.eval M (J (insertionInput w n j)) := by
  let U : Matrix (Fin r) (Fin r) R := 1+w.increment
  let J' : Test →ₗ[R] R := J.comp ((posterior s).comp
    (linear (Meet.Restart.Layer.block v.fixed v.homogeneous)))
  have hm (l : Fin r) : a.eval M (J' (w.centered l)) =
      ∑ i, a.eval M (U i l) * a.eval M (J (w.centered i)) := by
    refine (w.centered_motion a M l J).trans ?_
    rw [map_add,map_add,map_sum,map_sum]
    simp only [U,map_smul,smul_eq_mul,map_mul,Matrix.add_apply,map_add,add_mul,sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem l (mem_univ l)]
    · rw [Matrix.one_apply_eq,map_one,one_mul]
    · intro i _ hi
      rw [Matrix.one_apply_ne hi,map_zero,zero_mul]
  change a.eval M (J' (normalizedInsertion w w.centered (n+1) j)) =
    β • a.eval M (J (normalizedInsertion w w.centered n j))
  rw [insertion_apply,insertion_apply]
  simp only [hm,mul_sum]
  rw [sum_comm,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := congrArg (a.eval M) (scale_step w n i j)
  rw [map_sum,map_mul,c_eq_algebraMap,AlgHom.commutes,← Algebra.smul_def] at h
  rw [← smul_mul_assoc,← h,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul,mul_assoc]

/-- The part at energy three is the normalized neutral label. -/
theorem insertion_split (hi : Low.Inner v) (n : ℕ) (j : Fin r) :
    Product.Agrees a M (insertionInput w n j)
      ((neutral p w j).input n + remainderInput p w n j) := by
  let F := Band.ofLow z
  let O := (Band.lowRows p).operator
  let N := (a.eval M).toRingHom.mapMatrix F.correction
  let U := (a.eval M).toRingHom.mapMatrix F.unipotent
  let K := (a.eval M).toRingHom.mapMatrix (insertionCorrection w)
  let U' := (a.eval M).toRingHom.mapMatrix (1+w.increment)
  let T : Matrix (Band.EnergyIndex v 3 3) (Fin r) B := p.table a M w
  have hs : insertionInput w n j = normalizedInsertion w (fun l => O (w.centered l)) n j +
      remainderInput p w n j := by
    rw [insertionInput,remainderInput,normalizedInsertion,normalizedInsertion,normalizedInsertion,
      ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    exact (congrArg (insertionScale w n l j • ·) (add_sub_cancel (O (w.centered l)) _).symm).trans
      (smul_add (insertionScale w n l j) (O (w.centered l)) (insertionTail p w l))
  have hT : T*U' = U*T := by
    have h : T*(a.eval M).toRingHom.mapMatrix w.increment =
        (a.eval M).toRingHom.mapMatrix F.increment*T := p.match_block a M w hi
    dsimp only [U',U]
    rw [Band.Frame.unipotent,map_add,map_add,map_one,map_one,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_one,Matrix.one_mul,h]
  have hN : N*U = 1 := by rw [← map_mul,F.correction_mul,map_one]
  have hU : U'*K = 1 := by rw [← map_mul,insertion_mul,map_one]
  have h₁ : T*K = N*T := by
    calc
      _ = N*U*(T*K) := by rw [hN,Matrix.one_mul]
      _ = N*(U*T)*K := by simp only [Matrix.mul_assoc]
      _ = N*T*(U'*K) := by rw [← hT]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]
  have hK (k : ℕ) : T*K^k = N^k*T := by
    induction k with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one,Matrix.one_mul]
    | succ k ih => rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,h₁,← Matrix.mul_assoc,← pow_succ]
  have hKn (l : Fin r) : a.eval M (insertionScale w n l j) = a.eval M (C (β^n)) * (K^n) l j := by
    have h : (a.eval M).toRingHom.mapMatrix (insertionCorrection w^n) = K^n := map_pow _ _ _
    rw [insertionScale,map_mul,← h]
    rfl
  have hNn (k) : a.eval M ((F.correction^n).mulVec (fun i => p.row i (w.centered j)) k) =
      (N^n*T) k j := by
    have h : (a.eval M).toRingHom.mapMatrix (F.correction^n) = N^n := map_pow _ _ _
    rw [← h,Matrix.mul_apply,Matrix.mulVec,dotProduct,map_sum]
    exact sum_congr rfl fun _ _ => map_mul _ _ _
  intro J₀
  let J : Test →ₗ[R] R :=
    { toFun := evaluate J₀
      map_add' := map_add _
      map_smul' := fun c x => evaluate_smul J₀ c x }
  change a.eval M (J _) = a.eval M (J _)
  rw [hs,map_add,map_add,map_add,map_add]
  congr 1
  refine (insertion_apply a M w _ n j J).trans ?_
  have hr : a.eval M (J ((neutral p w j).input n)) =
      a.eval M (C (β^n)) * ∑ k, (N^n*T) k j * a.eval M (J (F.column k)) := by
    change a.eval M (J ((C (β^n) : R) • F.synth ((F.correction^n).mulVec
      (fun i => p.row i (w.centered j))))) = _
    rw [Band.Frame.synth_apply,map_smul,smul_eq_mul,map_mul,map_sum,map_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul,map_mul,hNn]
  have hl (l : Fin r) : a.eval M (J (O (w.centered l))) =
      ∑ k, T k l * a.eval M (J (F.column k)) := by
    rw [(Band.lowRows p).apply,map_sum,map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,map_mul]; rfl
  rw [hr,← hK]
  simp only [hKn,hl,mul_sum,Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
