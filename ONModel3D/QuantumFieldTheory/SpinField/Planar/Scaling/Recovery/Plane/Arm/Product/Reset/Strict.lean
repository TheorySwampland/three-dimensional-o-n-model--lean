module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Gram.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed.Codes
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Along
import Mathlib.Tactic.Ring

/-! The magnetic limit of the shrink factor is strictly positive. Where it
vanishes, the other share is the identity on the vacuum, and the vacuum
is a limit of vectors on which that share vanishes there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le)
open Hole (Reading)
open Collar (Reads Rule mix mix_wave eventually_fit)
open Intersection (closed applied ops)
open Product.Reset.Limit (balance balance_bound)
open Recovery.Plane.Embedding (realVector physical)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

private theorem rule_abs : Rule 1 (fun x _ => min 1 |x|) where
  nonneg := zero_le_one
  measurable := measurable_const.min measurable_fst.abs
  le_one x _ := (abs_of_nonneg (le_min zero_le_one (abs_nonneg x))).trans_le (min_le_left _ _)
  modulus x y x' y' := by
    have h : |min 1 (|x|) - min 1 (|x'|)| ≤ |x - x'| := by
      rw [min_comm 1, min_comm 1]
      exact (abs_inf_sub_inf_le_abs _ _ _).trans (abs_abs_sub_abs_le_abs_sub _ _)
    have h₀ : 0 ≤ min 1 |x| := le_min zero_le_one (abs_nonneg _)
    have h₀' : 0 ≤ min 1 |x'| := le_min zero_le_one (abs_nonneg _)
    have h₁ : |min 1 (|x|) - min 1 (|x'|)| ≤ 1 := abs_le.mpr
      ⟨by linarith only [h₀, min_le_left 1 (|x'|)], by linarith only [h₀', min_le_left 1 (|x|)]⟩
    rw [← sq_abs, one_mul]
    nlinarith only [h, h₁, abs_nonneg (min 1 (|x|) - min 1 (|x'|)), abs_nonneg (y - y')]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)

include r in
omit [IsProbabilityMeasure ρ] in
/-- A nonnegative diagonal has a reading with a nonnegative limit. -/
theorem exists_nonneg [IsProbabilityMeasure ρ] {D : Set ℂ} {s : ℕ → Reading} {σ : Field 2 → ℝ}
    (hv : (V : Filter Index) ≤ mesh U) (hs : Reads ρ π G a U D s σ)
    {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1) (h₀ : ∀ p w, 0 ≤ f p w)
    (h : Law.op V f hf (Ultra.vector V Wave.state) = Magnetic.op V s (Ultra.vector V Wave.state)) :
    ∃ (s' : ℕ → Reading) (σ' : Field 2 → ℝ), Reads ρ π G a U D s' σ' ∧ (∀ φ, 0 ≤ σ' φ) ∧
      Law.op V f hf (Ultra.vector V Wave.state) = Magnetic.op V s' (Ultra.vector V Wave.state) := by
  refine ⟨_, _, Reads.mix rule_abs r.mesh r.field hs hs, fun φ => le_min zero_le_one (abs_nonneg _), ?_⟩
  rw [← op_reading] at h ⊢
  refine (state_eq_iff V _ _ _ _).mpr (squeeze_zero' (.of_forall fun p => Finset.sum_nonneg fun w _ =>
    mul_nonneg (UniqueCFT.Entropy.weight_nonneg _ _) (sq_nonneg _)) ?_ ((state_eq_iff V _ _ _ _).mp h))
  filter_upwards [hv (eventually_fit U s)] with p hp
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (UniqueCFT.Entropy.weight_nonneg _ _)
  rw [mix_wave _ _ _ _ hp hp, min_eq_right ((s p.1).abs_wave_le_one p w)]
  refine sq_le_sq.mpr ?_
  rw [← abs_of_nonneg (h₀ p w)]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h₀ p w)])

omit [IsProbabilityMeasure ρ] in
/-- The magnetic vector of the limit of a reading. -/
theorem limit_vector {D : Set ℂ} {b : ℕ → Reading} {f : Field 2 → ℝ} (hb : Reads ρ π G a U D b f) :
    ∃ x : space μ, ⇑x.val =ᵐ[μ.toMeasure] fun φ => (f φ : ℂ) := by
  have hi : MemLp f 2 μ.toMeasure :=
    MemLp.of_bound (hb.2.1.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb.2.2.1 φ))
  have hx : hi.toLp f ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hb.2.1.stronglyMeasurable.aestronglyMeasurable.congr hi.coeFn_toLp.symm)
  exact ⟨realVector (hi.toLp f) hx,
    (Complex.ofRealCLM.coeFn_compLp' _).trans (hi.coeFn_toLp.fun_comp Complex.ofRealCLM)⟩

include r hν hS ha hl hn hu hv in
/-- A reading annihilates the vacuum exactly when its limit vanishes. -/
theorem reads_zero {D : Set ℂ} {b : ℕ → Reading} {f : Field 2 → ℝ} (hb : Reads ρ π G a U D b f) :
    Magnetic.op V b (Ultra.vector V Wave.state) = 0 ↔ f =ᵐ[μ.toMeasure] 0 := by
  obtain ⟨x, hx⟩ := limit_vector (μ := μ) hb
  have h := Action.represented_along r hν hS ha hl hn hu hv b x hx hb.2.2.2
  rw [Magnetic.op, Reading.multiplier_state, h,
    map_eq_zero_iff _ (LinearIsometry.injective _)]
  constructor
  · intro h₀
    have hz : ⇑x.val =ᵐ[μ.toMeasure] 0 := by
      rw [h₀]
      exact Lp.coeFn_zero ℂ 2 μ.toMeasure
    filter_upwards [hx, hz] with φ h₁ h₂
    exact Complex.ofReal_eq_zero.mp (h₁.symm.trans h₂)
  · intro h₀
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hx, h₀, Lp.coeFn_zero ℂ 2 μ.toMeasure] with φ h₁ h₂ h₃
    exact h₁.trans ((congrArg Complex.ofReal h₂).trans (Complex.ofReal_zero.trans h₃.symm))

private theorem op_zero (V : Ultrafilter Index) (h : ∀ p w, |(fun _ _ => 0 : Law.FunctionSpace) p w| ≤ 1) :
    Law.op V (fun _ _ => 0) h = 0 := by
  have hr (p : Index) : Law.row (fun _ _ => 0) p = 0 := by
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun w => ?_
    rw [Law.row_apply, Complex.ofReal_zero, zero_mul]
    rfl
  refine norm_le_zero_iff.mp (Ultra.norm_operator V le_rfl (.of_forall fun p => ?_))
  change ‖Law.row (fun _ _ => 0) p‖ ≤ 0
  rw [hr, norm_zero]

private theorem swap {V : Ultrafilter Index} {A B : Intersection.H V →L[ℂ] Intersection.H V}
    (h : Commute A B) (x : Intersection.H V) : A (B x) = B (A x) :=
  congrArg (fun L : Intersection.H V →L[ℂ] Intersection.H V => L x) h.eq

include r hν hS ha hl hn hu in
/-- The nonnegative limit of the share of a far side is strictly positive. -/
theorem strict {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y Q : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint X Y) (hXQ : Disjoint (closure X) (closure Q))
    (hZ : Bornology.IsBounded (X ∪ Q) ∨ Bornology.IsBounded (X ∪ Q)ᶜ)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y) (hrQ : Regular ρ ν μ π G a (X ∪ Q))
    (ho : Law.Outside (nested U W) a Y (balance a X Y Q))
    {s : ℕ → Reading} {σ : Field 2 → ℝ} (hs : Reads ρ π G a U Y s σ) (h₀ : ∀ φ, 0 ≤ σ φ)
    (h : Law.op (nested U W) (balance a X Y Q) (balance_bound a X Y Q) (Ultra.vector (nested U W) Wave.state) =
      Magnetic.op (nested U W) s (Ultra.vector (nested U W) Wave.state)) :
    ∀ᵐ φ ∂μ.toMeasure, 0 < σ φ := by
  let V := nested U W
  have hv : (V : Filter Index) ≤ mesh U := nested_le U hW
  have hd' : Disjoint X Q := hXQ.mono subset_closure subset_closure
  have hm : MemLp σ 2 μ.toMeasure :=
    MemLp.of_bound (hs.2.1.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hs.2.2.1 φ))
  have hJ := Action.strong_record r hu hrY hm s hs.1 hs.2.2.2
  let E : Set (Field 2) := {φ | hJ.mk σ φ = 0}
  have hE : MeasurableSet[Footprint.J μ (closure Y)ᶜ] E :=
    hJ.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  obtain ⟨b, f, hb, hf⟩ := Collar.exists_reads r hν hS ha hl hn hu hrY
    (F := E.indicator fun _ => 1) (measurable_const.indicator hE)
    fun φ => by by_cases hφ : φ ∈ E <;> simp [hφ]
  let ω := Ultra.vector V Wave.state
  let R := Ultra.vector V (Law.root a X Y hXY)
  let R' := Ultra.vector V (Law.root a X Q hd')
  let T := Law.op V (balance a X Y Q) (balance_bound a X Y Q)
  let T' := Law.op V (balance a X Q Y) (balance_bound a X Q Y)
  let B := Magnetic.op V b
  let bs (i : ℕ) := Magnetic.multiply (b i) (s i)
  have hbs : Reads ρ π G a U Y bs fun φ => f φ * σ φ := hb.multiply r.mesh r.field hs
  have hbs₀ : Magnetic.op V bs ω = 0 := by
    refine (reads_zero r hν hS ha hl hn hu hv hbs).mpr ?_
    filter_upwards [hf, hJ.ae_eq_mk] with φ h₁ h₂
    rw [h₁, h₂]
    by_cases hφ : φ ∈ E
    · rw [show hJ.mk σ φ = 0 from hφ, mul_zero]
      rfl
    · rw [Set.indicator_of_notMem hφ, zero_mul]
      rfl
  have hBTω : B (T ω) = 0 := by
    rw [show T ω = Magnetic.op V s ω from h, ← mul_apply_eq_comp, ← Magnetic.op_multiply]
    exact hbs₀
  have hbsR : Magnetic.op V bs R = 0 := by
    have hz := root_of_state V a hXY (fun p => (bs p.1).wave p) (fun _ _ => 0)
      (fun p => (bs p.1).abs_wave_le_one p) (fun _ _ => by simp) (reading_outside hv hbs.1)
      (.of_forall fun _ _ _ _ => rfl) (by rw [op_reading, op_zero, zero_apply]; exact hbs₀)
    rwa [op_reading, op_zero, zero_apply] at hz
  have hTR : T R = Magnetic.op V s R := by
    have hz := root_of_state V a hXY _ (fun p => (s p.1).wave p) (balance_bound a X Y Q)
      (fun p => (s p.1).abs_wave_le_one p) ho (reading_outside hv hs.1) h
    rwa [op_reading] at hz
  have hgen : B (T' R') = 0 := by
    rw [show T' R' = T R from Limit.balance_root a X Q Y V hd' hXY, hTR, ← mul_apply_eq_comp,
      ← Magnetic.op_multiply]
    exact hbsR
  let K := (B * T').toLinearMap.ker
  have hK : IsClosed (K : Set (Intersection.H V)) := (B * T').isClosed_ker
  have hmem : ω ∈ K := by
    have hvac := Collar.vacuum_mem r hν hS ha hl hn hu hW ht he hoX hbX hXQ hd' hZ hrX hrQ
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK hvac
    rintro _ ⟨_, ⟨u, _, rfl⟩, _, ⟨_, ⟨v, _, rfl⟩, _, rfl, rfl⟩, rfl⟩
    change B (T' (Magnetic.op V u (Magnetic.op V v R'))) = 0
    rw [swap (Law.op_read V _ (balance_bound a X Q Y) u), swap (Law.op_read V _ (balance_bound a X Q Y) v),
      swap (Diagonal.op_commute V b u), swap (Diagonal.op_commute V b v), hgen, map_zero, map_zero]
  have hB : B ω = 0 := by
    have hsum : T ω + T' ω = ω := Limit.balance_state a X Y Q V
    rw [← hsum, map_add, hBTω, zero_add]
    exact hmem
  have hzero := (reads_zero r hν hS ha hl hn hu hv hb).mp hB
  filter_upwards [hzero, hf, hJ.ae_eq_mk] with φ h₁ h₂ h₃
  refine (h₀ φ).lt_of_ne fun hne => ?_
  have hφ : φ ∈ E := (h₃.symm.trans hne.symm : hJ.mk σ φ = 0)
  rw [h₂, Set.indicator_of_mem hφ] at h₁
  exact one_ne_zero h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
