module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative
import Mathlib.Tactic.Linarith

/-! The lattice planes as a frame of the real physical space. A physical
vector is read at every mesh through one bounded linear choice of its rows.
Every priced reading at a fixed physical distance is approximated in the
frame, and nonnegative rows give nonnegative plane vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity

open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality
open Filter MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested nested_le toWhole family)
open Equator.Plane.Bridge (Config)
open Selection.Threshold (Fiber)
open Selection.Network.Eliminate.Origin.Outside (V)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing
open Thermal.Exclusion.Detection.Positive.Cross (Space Frame wave)
open Thermal.Exclusion.Wall (vacuum)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => Reality.plane hν (nested_le U hW) ht

include ht in
theorem exists_rows : ∃ σ : Ultra.Space U (family ν) →ₗ[ℂ] Ultra.sections (family ν),
    ∀ x, Ultra.vector U (σ x) = x := by
  have hs := Ultra.vector_surjective (E := family ν) U (n := fun i => ⌊t i⌋₊)
    (tendsto_nat_floor_atTop.comp ht)
  obtain ⟨σ,hσ⟩ := (Ultra.vector U (E := family ν)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨σ, fun x => DFunLike.congr_fun hσ x⟩

/-- A linear choice of rows for the vectors of the limit space. -/
def chosen : Ultra.Space U (family ν) →ₗ[ℂ] Ultra.sections (family ν) :=
  (exists_rows (ν := ν) ht).choose

theorem chosen_spec (x : Ultra.Space U (family ν)) : Ultra.vector U (chosen ht x) = x :=
  (exists_rows (ν := ν) ht).choose_spec x

/-- Rows of the same limit vector are asymptotically equal. -/
theorem rows_close {x y : Ultra.sections (family ν)} (h : Ultra.vector U x = Ultra.vector U y) :
    Tendsto (fun i => ‖x.val i - y.val i‖) U (𝓝 0) := by
  have hn := Ultra.norm_vector U (x - y)
  have hz : Ultra.vector U (x - y) = 0 :=
    (LinearMap.map_sub (Ultra.vector U (E := family ν)) x y).trans (sub_eq_zero.mpr h)
  rw [hz, norm_zero] at hn
  exact hn

/-- The plane reading of a limit vector at mesh i. -/
def reading (i : ℕ) (x : Ultra.Space U (family ν)) : Space := carry hν ((chosen ht x).val i)

theorem reading_add (i : ℕ) (x y : Ultra.Space U (family ν)) :
    reading hν ht i (x+y) = reading hν ht i x + reading hν ht i y := by
  unfold reading
  rw [map_add]
  exact map_add (carry hν) _ _

theorem reading_smul (i : ℕ) (a : ℝ) (x : Ultra.Space U (family ν)) :
    reading hν ht i ((a:ℂ) • x) = a • reading hν ht i x := by
  unfold reading
  rw [map_smul]
  exact map_smul (carry hν) a _

theorem reading_close {x : Ultra.Space U (family ν)} {v : Ultra.sections (family ν)}
    (hv : x = Ultra.vector U v) :
    Tendsto (fun i => dist (carry hν (v.val i)) (reading hν ht i x)) U (𝓝 0) := by
  have h : Ultra.vector U v = Ultra.vector U (chosen ht x) := by rw [chosen_spec, hv]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (rows_close h)
  rw [reading, dist_eq_norm, ← map_sub]
  exact carry_le hν _

/-- Real vectors keep their norm. -/
theorem reading_norm {x : Ultra.Space U (family ν)} (hx : limitAct (wholes ν) U x = x) :
    Tendsto (fun i => ‖reading hν ht i x‖) U (𝓝 ‖x‖) := by
  let ξ := chosen ht x
  have hξ : Ultra.vector U ξ = x := chosen_spec ht x
  have hr : Ultra.vector U (rows (wholes ν) ξ) = Ultra.vector U ξ := by
    rw [← limit_vector, hξ, hx]
  have hc := rows_close hr.symm
  have hn := Ultra.norm_vector U ξ
  rw [hξ] at hn
  have hlow := hn.sub hc
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hn (fun i => ?_) fun i => carry_le hν _
  have h := le_carry hν (ξ.val i)
  have he : (rows (wholes ν) ξ).val i = (whole ν).act (ξ.val i) := rfl
  simp only [he]
  exact sub_le_iff_le_add.mpr h

/-- The forecasts of priced readings are readings of one real physical vector. -/
theorem level_wave {r h : ℕ → ℕ} {X : ℕ → Thermal.Exclusion.Wall.Observable} {Q A u : ℝ}
    (hQ : 0 < Q) (hA : 0 < A) (hr : Tendsto r U atTop)
    (har : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) U (𝓝 A)) (hu : 18 < u)
    (hhr : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) U (𝓝 u))
    (hX : ∀ᶠ i in U, DependsOn (X i) (box (r i) : Set Site) ∧ (∀ σ, 0 ≤ X i σ) ∧
      prediction (X i) (r i) ≤ Q) :
    ∃ y : H, (Θ).act y = y ∧
      Tendsto (fun i => dist (wave (h i) (X i)) (reading hν ht i (toWhole hν hW ht y))) U (𝓝 0) := by
  have hb (i) : IsBoundedObservable (X i) := IsBoundedObservable.of_continuous (X i).continuous
  obtain ⟨v,hv,y,hy⟩ := prepare (X := fun i => ⇑(X i)) hν hW ht hQ hA hr har hu hhr
    (hX.mono fun i hi => ⟨hb i,hi.1,hi.2.1,hi.2.2⟩)
  refine ⟨y,?_,?_⟩
  · apply (toWhole hν hW ht).injective
    rw [toWhole_real, hy, limit_vector]
    apply Ultra.vector_eq
    filter_upwards [hv, hX] with i hi hxi
    obtain ⟨hB,he⟩ := hi
    have hr : (rows (wholes ν) v).val i = (whole ν).act (v.val i) := rfl
    rw [hr, he]
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [Reality.square_ae ν.toMeasure (V ν (h i) (X i) hB).val,
      Selection.Network.Eliminate.Origin.Outside.V_nonneg ν (h i) (X i) hB hxi.2.1] with σ h₁ h₂
    refine h₁.trans ?_
    exact Complex.conj_eq_iff_im.mpr h₂.2
  · refine (reading_close hν ht hy).congr' ?_
    filter_upwards [hv] with i hi
    obtain ⟨hB,he⟩ := hi
    rw [he, carry_wave]

section Fiber

/-- A fiber is realized by the real vectors of a conjugation. -/
structure Realizes {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : UniqueCFT.Entropy.PulseWord.Algebra.Conjugation F) (P : Fiber) (j : P.E → F) : Prop where
  add : ∀ z w, j (z+w) = j z + j w
  smul : ∀ (a : ℝ) z, j (a • z) = (a:ℂ) • j z
  norm : ∀ z, ‖j z‖ = ‖z‖
  fixed : ∀ z, J.act (j z) = j z
  onto : ∀ y, J.act y = y → ∃ z, j z = y

variable {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) ht}
    (hj : Realizes (Reality.plane hν (nested_le U hW) ht) P j)

/-- The lattice planes as a frame of a fiber realized by real vectors. -/
def frame : Frame P (U : Filter ℕ) where
  lift i := {
    toFun z := reading hν ht i (toWhole hν hW ht (j z))
    map_add' z w := by rw [hj.add, map_add, reading_add]
    map_smul' a z := by
      rw [hj.smul, map_smul, reading_smul]
      rfl }
  norm z := by
    have hr : limitAct (wholes ν) U (toWhole hν hW ht (j z)) = toWhole hν hW ht (j z) := by
      rw [← toWhole_real, hj.fixed]
    have h := reading_norm hν ht hr
    rwa [LinearIsometry.norm_map, hj.norm] at h

theorem frame_lift (i : ℕ) (z : P.E) :
    (frame hν hW ht hj).lift i z = reading hν ht i (toWhole hν hW ht (j z)) := rfl

/-- All priced local readings are approximated in the physical space. -/
theorem frame_local {r : ℕ → ℕ} {A : ℝ} (hA : 0 < A)
    (hr : Tendsto r U atTop)
    (har : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) U (𝓝 A)) {J : ℕ} (hJ : 4 ≤ J) :
    Local (frame hν hW ht hj) r (fun i => distance (r i) J) := by
  intro X Q hQ hX ε hε
  have hf : (32:ℝ) ≤ Mixing.factor J := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hJ
    unfold Mixing.factor
    linarith
  have hh : Tendsto (fun i => (distance (r i) J : ℝ) / (r i : ℝ)) U (𝓝 (Mixing.factor J)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually_ge_atTop 1] with i hi
    have hi' : (r i : ℝ) ≠ 0 := by positivity
    rw [cast_distance, mul_div_cancel_right₀ _ hi']
  obtain ⟨y,hy,hd⟩ := level_wave hν hW ht hQ hA hr har (by linarith : 18 < Mixing.factor J) hh hX
  obtain ⟨z,rfl⟩ := hj.onto y hy
  exact ⟨z, hd.eventually_le_const hε⟩

/-- The physical vectors with nonnegative rows. -/
def Nonnegative (x : H) : Prop :=
  ∃ ξ : Ultra.sections (family ν), toWhole hν hW ht x = Ultra.vector U ξ ∧
    ∀ i, ∀ᵐ σ ∂ν.toMeasure, 0 ≤ ((ξ.val i).val σ).re ∧ ((ξ.val i).val σ).im = 0

/-- Nonnegative physical vectors have nonnegative plane readings. -/
theorem frame_positive (hp : ∀ z ∈ P.positive, Nonnegative hν hW ht (j z)) :
    PositivePlane (frame hν hW ht hj) := by
  intro z hz
  obtain ⟨ξ,hξ,hn⟩ := hp z hz
  refine ⟨fun i => carry hν (ξ.val i), .of_forall fun i => ?_, reading_close hν ht hξ⟩
  filter_upwards [carry_ae hν (ξ.val i),
    (back_preserving hν).quasiMeasurePreserving.ae (hn i)] with σ h₁ h₂
  rw [h₁]
  exact h₂.1

end Fiber
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity
end
