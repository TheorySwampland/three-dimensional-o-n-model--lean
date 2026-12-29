module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-! Sorting the time coordinates transports the forward Wick estimate to
any pairwise time-separated configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical Filter MeasureTheory NonGaussian.Pairing QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Interaction (Reconstructs)
open Equator.Rigid
open FirstZero.Ball (RealWord)

variable {Q : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {Δ : ℝ}

private theorem kernel_permute {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) (π : Equiv.Perm (Fin n)) :
    Equator.Magnetic.kernel Q n (l ∘ π) (x ∘ π) = Equator.Magnetic.kernel Q n l x := by
  simp only [Equator.Magnetic.kernel, ite_eq_left (hx.comp π.injective), ite_eq_left hx]
  apply congrArg (limUnder atTop)
  funext m
  unfold RealWord mixedMoment
  exact integral_congr_ae (.of_forall fun ω => Equiv.prod_comp π fun i =>
    ω (componentTest (l i) (Rotation.probes x m i)))

private theorem ordered_gap {n : ℕ} (t : Fin n → ℝ) (h : ℝ) (ht : Monotone t)
    (hs : ∀ i j, i ≠ j → h ≤ |t i - t j|) :
    ∀ i j, i < j → ((j.val - i.val : ℕ) : ℝ) * h ≤ t j - t i := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    have hg : Monotone (fun i : Fin (n+1) => t i - (i.val : ℝ) * h) := by
      refine Fin.monotone_iff_le_succ.mpr fun i => ?_
      have hi := i.castSucc_lt_succ
      have he := hs i.succ i.castSucc hi.ne.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (ht hi.le))] at he
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [he]
    intro i j hij
    have he := hg hij.le
    change t i - (i.val : ℝ) * h ≤ t j - (j.val : ℝ) * h at he
    rw [Nat.cast_sub (show i.val ≤ j.val from hij.le), sub_mul]
    linarith only [he]

/-- The bound is independent of the order used to list pairwise separated time coordinates. -/
theorem wick_spaced (hm : Reconstructs Q B W) (hu : Calibrated Q Δ) (ha : 0 < line Q 1)
    (hw : WordBound Q) (hd : 1/2 < Δ) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → (∀ a b, a ≠ b → h ≤ |x a 0 - x b 0|) →
      |Equator.Magnetic.kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n := by
  obtain ⟨C,hC,hW⟩ := wick_bound hm hu ha hw hd
  refine ⟨C,hC,fun n l x h hh hx => ?_⟩
  let t : Fin n → ℝ := fun i => x i 0
  have hi : Function.Injective t := by
    intro a b he
    by_contra hab
    have hp := hx a b hab
    change t a = t b at he
    rw [show x a 0 = x b 0 from he, sub_self, abs_zero] at hp
    exact hh.not_ge hp
  let π := Tuple.sort t
  have hg := ordered_gap (t ∘ π) h (Tuple.monotone_sort t) fun a b hab =>
    hx (π a) (π b) (π.injective.ne hab)
  have hp := kernel_permute (Q := Q) l (x := x) (fun _ _ he => hi (congrFun he 0)) π
  calc
    _ = |Equator.Magnetic.kernel Q n (l ∘ π) (x ∘ π)| := congrArg abs hp.symm
    _ ≤ _ := hW n (l ∘ π) (x ∘ π) h hh hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
