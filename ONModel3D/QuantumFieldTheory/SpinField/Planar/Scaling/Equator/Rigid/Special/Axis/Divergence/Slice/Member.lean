module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock.Law
public import Mathlib.Analysis.Complex.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A field functional and its reflection in the plane at time b give a pair
of physical vectors. For a product of phases at times below 2b the pair
is one of the Euclidean products of local contractions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Probe (Clock chain increments increments_zero increments_succ)
open Recovery.Plane (Realization space project vacuum)
open Recovery.Plane.Embedding (j j_vacuum)
open Margin (clock clock_intertwines)
open Margin.Sequence (Reading)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Selection.Letter.Packet.Field.Annulus (move)
open Equator.Loop.Time
open Local (products ray)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "E" => Light.Plane.Hilbert hν hv (ht.mono_left hu)
local notation "T" => Light.Plane.time hν hv (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν hv (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu hv ht he
local notation "C" => clock r hν hS ha hl hn hu hv ht he

include hν in
theorem plane_clock : Clock T Ω where
  unit := Light.Plane.origin_norm hν hv (ht.mono_left hu)
  zero := Light.Plane.time_zero hν hv (ht.mono_left hu)
  add hz hw := Light.Plane.time_add hν hv (ht.mono_left hu) hz hw
  adjoint hz := Light.Plane.time_star hν hv (ht.mono_left hu) hz
  fixed hz := Light.Plane.time_origin hν hv (ht.mono_left hu) hz
  bound hz := Light.Plane.time_norm hν hv (ht.mono_left hu) hz
  strong x := Light.Plane.time_continuous hν hv (ht.mono_left hu) x
  orbit x := ((Lower.Surface.clockAxis hν hv (ht.mono_left hu)).upper x).1

theorem chain_map (k : ℕ) (d : Fin k → ℂ) (hd : ∀ i, 0 ≤ (d i).im)
    (B : Fin k → space Q →L[ℂ] space Q) (A : Fin k → E →L[ℂ] E)
    (h : ∀ i x, A i (J x) = J (B i x)) : J (chain C (vacuum Q) k d B) = chain T Ω k d A := by
  induction k with
  | zero => exact j_vacuum r hν hS ha hl hn hu hv ht he
  | succ k ih =>
    change J (C (d 0) (B 0 (chain C (vacuum Q) k (Fin.tail d) (Fin.tail B)))) =
      T (d 0) (A 0 (chain T Ω k (Fin.tail d) (Fin.tail A)))
    rw [clock_intertwines r hν hS ha hl hn hu hv ht he (hd 0),← h 0,
      ih (Fin.tail d) (fun i => hd i.succ) (Fin.tail B) (Fin.tail A) fun i => h i.succ]

/-- The physical vector of a field functional. -/
def state (X : Lp ℂ 2 Q.toMeasure) : E := J (project Q X)

/-- The conjugate functional of the reflected field. -/
def flip (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) : Lp ℂ 2 Q.toMeasure :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp
    (Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hν hS ha hl b) X)

theorem flip_ae (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) :
    ⇑(flip hν hS ha hl b X) =ᵐ[Q.toMeasure] fun w => conj (X (turn b w)) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hν hS ha hl b) X),
    Lp.coeFn_compMeasurePreserving X (turn_preserving hν hS ha hl b)] with w h₁ h₂
  rw [flip,h₁]
  exact congrArg conj h₂

/-- The pair of a functional and its reflection. -/
def pair (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) : E × E :=
  (state r hν hS ha hl hn hu hv ht he X,state r hν hS ha hl hn hu hv ht he (flip hν hS ha hl b X))

theorem increments_pos {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (hm : StrictMono s) (i : Fin k) :
    0 < increments s i := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    cases i using Fin.cases with
    | zero => rw [increments_zero]; exact hs 0
    | succ i => rw [increments_succ]; exact sub_pos.mpr (hm i.castSucc_lt_succ)

theorem member {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (hm : StrictMono s) {b : ℝ}
    (hb : ∀ i, s i < 2*b) (B : Fin k → Reading Q zeroRecord) (c : Fin k → ℝ)
    {A : Fin k → E →L[ℂ] E} (hA : ∀ i, IsSelfAdjoint (A i))
    (h : ∀ i x, A i (J x) = J ((B i).multiplier x)) {N : Set (E →L[ℂ] E)}
    (hN : ∀ i q, phase (A i) q ∈ N) :
    ∃ Y : Lp ℂ 2 Q.toMeasure, (⇑Y =ᵐ[Q.toMeasure] fun w =>
        ∏ i, Complex.exp (Complex.I * c i * (B i).value (move (Pi.single 0 (s i)) w))) ∧
      pair r hν hS ha hl hn hu hv ht he b Y ∈ products T Ω N b := by
  let s' (i : Fin k) := 2*b - s i.rev
  have hs' (i : Fin k) : 0 < s' i := sub_pos.mpr (hb _)
  have hm' : StrictMono s' := fun i l hil => by
    have := hm (Fin.rev_lt_rev.mpr hil)
    unfold s'
    linarith only [this]
  obtain ⟨Y,_,hY,hp⟩ := word r hν hS ha hl hn hu hv ht he s (increments_pos hs hm) B c
  obtain ⟨Z,_,hZ,hq⟩ := word r hν hS ha hl hn hu hv ht he s' (increments_pos hs' hm')
    (fun i => B i.rev) (fun i => -c i.rev)
  refine ⟨Y,hY,k,fun i => phase (A i) (c i),s,fun i => ⟨phase_norm (hA i) _,hN i _⟩,
    increments_pos hs hm,increments_pos hs' hm',Prod.ext ?_ ?_⟩
  · change J (project Q Y) = _
    rw [hp]
    refine chain_map r hν hS ha hl hn hu hv ht he k _ (fun i => ?_) _ _
      fun i => phase_intertwine (J).toContinuousLinearMap (h i) (c i)
    simpa using (increments_pos hs hm i).le
  · have hf : flip hν hS ha hl b Y = Z := by
      apply Lp.ext
      filter_upwards [flip_ae hν hS ha hl b Y,(turn_preserving hν hS ha hl b).quasiMeasurePreserving.ae_eq_comp hY,
        hZ,ae_all_iff.mpr fun i => turn_reading hν hS ha hl hn (B i) b (s i)] with w h₁ h₂ h₃ h₄
      rw [h₁,h₃]
      refine (congrArg conj h₂).trans ?_
      change conj (∏ i, Complex.exp (Complex.I * c i * (B i).value (move (Pi.single 0 (s i)) (turn b w)))) = _
      rw [map_prod]
      refine (Equiv.prod_comp Fin.revPerm _).symm.trans (Finset.prod_congr rfl fun i _ => ?_)
      rw [Fin.revPerm_apply,h₄ i.rev,← Complex.exp_conj]
      simp [s']
    change J (project Q (flip hν hS ha hl b Y)) = _
    rw [hf,hq]
    refine chain_map r hν hS ha hl hn hu hv ht he k _ (fun i => ?_) _ _ fun i x => ?_
    · simpa using (increments_pos hs' hm' i).le
    · rw [phase_star (hA i.rev)]
      exact phase_intertwine (J).toContinuousLinearMap (h i.rev) (-c i.rev) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
