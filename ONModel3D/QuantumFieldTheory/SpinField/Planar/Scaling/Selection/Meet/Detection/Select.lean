module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Tactic.Abel

/-! Select one finite detector using stationary variations. Read the
same series as scalar word probabilities and as a vector of detector
values, including the zeroth-order terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection

open Reference Coupling Asymptotics Filter Finset
open scoped Classical
open scoped Topology

section
variable {A E F X : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- All finite cylinder readings of a signed functional. For the
finite selection argument only preservation of a zero marginal under
restriction is needed. -/
structure Cylinders (A F : Type*) [Fintype A] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  read : ∀ s : Finset Site, F →L[ℝ] ((↥s → A) → ℝ)
  restrict : ∀ s t : Finset Site, s ⊆ t → ∀ d, read t d = 0 → read s d = 0

namespace Cylinders

variable (R : Cylinders A F)

def table (d : F) : Table A := fun s => R.read s d

def entry (s : Finset Site) (w : ↥s → A) :=
  (ContinuousLinearMap.proj w).comp (R.read s)

def operator (D : Detector A X) : F →L[ℝ] X :=
  ∑ w, (R.entry D.sites w).smulRight (D.test w)

theorem operator_apply (D : Detector A X) (d : F) :
    R.operator D d = D.eval (R.table d) := by
  rw [operator,_root_.sum_apply]
  rfl

variable [FiniteDimensional ℝ X]

/-- One finite cylinder suffices, even if the separating family was
originally indexed by all finite supports. -/
theorem support (J : X →L[ℝ] F) (h : ∀ x, (∀ s, R.read s (J x) = 0) → x = 0) :
    ∃ s, LinearMap.ker ((R.read s).comp J).toLinearMap = ⊥ := by
  let N (s) := LinearMap.ker ((R.read s).comp J).toLinearMap
  let d (s) := Module.finrank ℝ (N s)
  have hex : ∃ n, ∃ s, d s = n := ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hex
  have hmin (t) : d s ≤ d t := hs.le.trans (Nat.find_min' hex ⟨t,rfl⟩)
  refine ⟨s,eq_bot_iff.mpr ?_⟩
  intro x hx
  refine (Submodule.mem_bot _).mpr (h x fun t => ?_)
  have hu : N (s ∪ t) ≤ N s := fun z hz =>
    R.restrict s (s ∪ t) subset_union_left (J z) hz
  have he := Submodule.eq_of_le_of_finrank_le hu (hmin (s ∪ t))
  have hv : x ∈ N (s ∪ t) := he.symm ▸ (show x ∈ N s from hx)
  exact R.restrict t (s ∪ t) subset_union_right (J x) hv

theorem detector (J : X →L[ℝ] F) (h : ∀ x, (∀ s, R.read s (J x) = 0) → x = 0) :
    ∃ D : Detector A X, ∀ x, R.operator D (J x) = x := by
  obtain ⟨s,hs⟩ := R.support J h
  obtain ⟨W,hW⟩ := LinearMap.exists_leftInverse_of_injective _ hs
  let D : Detector A X := ⟨s,fun w => W (Pi.single w 1)⟩
  refine ⟨D,fun x => ?_⟩
  rw [operator_apply]
  let f := R.read s (J x)
  have hw : W f = x := DFunLike.congr_fun hW x
  have hf : ∑ w, f w • (Pi.single w 1 : (↥s → A) → ℝ) = f := by
    simp_rw [← Pi.single_smul,smul_eq_mul,mul_one]
    exact Finset.univ_sum_single f
  change ∑ w, f w • W (Pi.single w 1) = _
  simpa only [map_sum,map_smul] using (congrArg W hf).trans hw

/-- The actual detector recovers the potential coordinate from each
stationary reading. Injectivity on the full space of functionals is
unnecessary. -/
theorem stationary [CompleteSpace F] {I : X →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    (hC : ‖C‖ < 1)
    (h : ∀ x d, d = B (I x) + C d → (∀ s, R.read s d = 0) → x = 0) :
    ∃ D : Detector A X, Separates I B C (R.operator D) ∧
      ∀ x d, d = B (I x) + C d → D.eval (R.table d) = x := by
  obtain ⟨J,hJ⟩ := Coupling.solve (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)) hC (B.comp I)
  obtain ⟨D,hD⟩ := R.detector J (fun x => h x (J x) (hJ x))
  have hr (x d) (he : d = B (I x) + C d) : R.operator D d = x := by
    have hj : J x = B (I x) + C (J x) := hJ x
    have hd : d-J x = C (d-J x) := by
      rw [map_sub]
      conv_lhs => rw [he,hj,add_sub_add_left_eq_sub]
    have hz : d-J x = 0 := by
      by_contra hn
      have hu : ‖C (d-J x)‖ < ‖d-J x‖ := (C.le_opNorm _).trans_lt
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hC)
      exact hu.ne (congrArg norm hd.symm)
    rw [sub_eq_zero.mp hz,hD]
  exact ⟨D,fun x d he hz => (hr x d he).symm.trans hz,fun x d he =>
    (R.operator_apply D d).symm.trans (hr x d he)⟩

end Cylinders

end

open Posterior Resolvent Trajectory

variable {ι A E F X : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {a : ι → ℝ} {b : Base ι E F}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}
    {v : ι → ℤ → E} {p : ι → ℤ → F} {y : ι → X}
    {t : ι → Table A} {i : ℤ} {S : Finset Site}

/-- Add the original base law to the series of signed variations. -/
def signal (b : Base ι E F) (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F)))
    (i : ℤ) (s : ι) :=
  constFormalMultilinearSeries ℝ X (b.law s i) +
    (ContinuousLinearMap.snd ℝ E F).compFormalMultilinearSeries (layer (r s) i)

theorem signal_jet (b : Base ι E F) (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F)))
    (i : ℤ) (m : ℕ) (y : ι → X) (s : ι) :
    jet (signal b r i) m y s = b.law s i + (jet r m y s i).2 := by
  change _ = b.law s i + ContinuousLinearMap.snd ℝ E F (atLayer (E × F) i (jet r m y s))
  simp only [jet_eq_sum,term,signal,FormalMultilinearSeries.add_apply,_root_.add_apply,
    sum_add_distrib,layer,ContinuousLinearMap.compFormalMultilinearSeries_apply',map_sum]
  congr 1
  rw [sum_range_succ']
  simp only [constFormalMultilinearSeries_apply_succ,_root_.zero_apply,sum_const_zero,zero_add]
  rfl

theorem signal_bound (hQ : Mild l b.law) (hr : Growth l (fun s => layer (r s)))
    (i : ℤ) : BoundedCoeff l (signal b r i) := by
  have hc : BoundedCoeff l (fun s => constFormalMultilinearSeries ℝ X (b.law s i)) := by
    intro k
    cases k with
    | zero =>
      refine (IsBigO.of_norm_le fun s => ?_).trans (hQ.fixed i).norm_left
      exact (ContinuousMultilinearMap.curry0_norm
        (constFormalMultilinearSeries ℝ X (b.law s i) 0)).symm.le
    | succ k =>
      simp only [constFormalMultilinearSeries_apply_succ]
      exact isBigO_zero _ _
  exact Path.Series.bounded_add hc
    (Path.Series.bounded_linear (ContinuousLinearMap.snd ℝ E F) (hr.fixed i))

namespace Cylinders

variable (R : Cylinders A F)

def words (b : Base ι E F) (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F)))
    (i : ℤ) : Expansion ι A X :=
  fun S w s => (R.entry S w).compFormalMultilinearSeries (signal b r i s)

theorem word_bound (hQ : Mild l b.law) (hr : Growth l (fun s => layer (r s)))
    (i : ℤ) (S : Finset Site) (w : ↥S → A) : BoundedCoeff l (R.words b r i S w) :=
  Path.Series.bounded_linear (R.entry S w) (signal_bound hQ hr i)

/-- The scalar probability coefficients and the detector series
agree on every multilinear input. -/
theorem series (D : Detector A X) (b : Base ι E F)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))) (i : ℤ) :
    D.series (R.words b r i) = b.column (R.operator D) r i := by
  funext s k
  apply ContinuousMultilinearMap.ext
  intro z
  rw [Detector.series,_root_.sum_apply]
  change D.eval (R.table (signal b r i s k z)) = _
  rw [← R.operator_apply]
  cases k with
  | zero =>
    change R.operator D (b.law s i + (r s 0 z i).2) = _
    rw [map_add]
    rfl
  | succ k =>
    simp only [signal,Base.column,FormalMultilinearSeries.add_apply,
      constFormalMultilinearSeries_apply_succ,zero_add]
    rfl

theorem drift (D : Detector A X) (b : Base ι E F)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))) :
    D.series (R.words b r 1) - D.series (R.words b r 0) = b.drift (R.operator D) r := by
  rw [series,series]
  rfl

/-- Arbitrary-order agreement at an actual finite table, before
substitution of the response. -/
def Approximates (l : Filter ι) (a : ι → ℝ) (p : ι → ℤ → F)
    (t : ι → Table A) (i : ℤ) (S : Finset Site) : Prop :=
  ∀ w : ↥S → A, ∀ N : ℕ, (fun s => R.entry S w (p s i) - t s S w) =O[l] fun s => a s ^ N

variable {R}

theorem Approximates.readout (D : Detector A X) (h : R.Approximates l a p t i D.sites)
    (N : ℕ) : (fun s => R.operator D (p s i) - D.eval (t s)) =O[l] fun s => a s ^ N := by
  let g (w : ↥D.sites → A) (s : ι) := (R.entry D.sites w (p s i) - t s D.sites w) • D.test w
  have he : (fun s => ∑ w, g w s) =O[l] fun s => a s ^ N := by
    apply IsBigO.fun_sum (A := g)
    intro w _
    exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test w)).isBigO_comp _ _).trans (h w N)
  refine he.congr_left fun s => ?_
  rw [R.operator_apply,Detector.eval,Detector.eval,← sum_sub_distrib]
  simp only [g,sub_smul]
  rfl

theorem Approximates.accurate (h : R.Approximates l a p t i S)
    (ha : PositiveScale l a) (hc : b.Along l a r y v p) :
    Accurate l y a t (R.words b r i) S := by
  intro w N
  filter_upwards [Trajectory.accurate ha hc,eventually_ge_atTop N] with k hk hN
  have ht : (fun s => jet r k y s i - b.state v p s i) =O[l] fun s => a s ^ N := by
    refine ((hk (Position.fixed ha i)).neg_left.congr_left
      (fun _ => neg_sub _ _)).trans ?_
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [ha.pos,ha.zero.eventually_le_const zero_lt_one] with s hs hu
    rw [Real.norm_of_nonneg (pow_nonneg hs.le _)]
    exact pow_le_pow_of_le_one hs.le hu hN
  have hh := ((reading E (R.entry S w)).isBigO_comp _ l).trans ht
  refine (hh.add (h w N)).congr_left ?_
  intro s
  have hj : jet (R.words b r i S w) k y s = R.entry S w (jet (signal b r i) k y s) :=
    Green.observe_jet (fun _ => R.entry S w) (signal b r i) k y s
  rw [hj,signal_jet,map_sub,map_add]
  change R.entry S w (jet r k y s i).2 - R.entry S w (p s i - b.law s i) +
    (R.entry S w (p s i) - t s S w) = _
  rw [map_sub]
  abel

end Cylinders

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection
