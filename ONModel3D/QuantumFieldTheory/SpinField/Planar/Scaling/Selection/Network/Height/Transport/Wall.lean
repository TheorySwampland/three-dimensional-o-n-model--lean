module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Vector
import Mathlib.Tactic.FinCases

/-! The conditional expectation obtained by turning a wall is the
actual plane reading of the same bounded Borel function. Thus a
strong reading identifies any representing physical vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Stiffness.Markov (reindex)
open Recovery.Plane (face)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (family Whole Hilbert nested_le toWhole)
open Equator.Rigid.Special.Axis.Dilation
open Equator.Rigid.Special.Axis.Purity
open Equator.Peak.Wall.Width (Reading)
open Eliminate.Origin.Outside (turn turn_apply)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (borel borel_zero)
open Thermal.Exclusion.Wall (vacuum)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

theorem carry_borel {X : Observable} (hX : IsBoundedObservable X) {k : ℕ}
    {w : Whole ν} (hw : ⇑w.val =ᵐ[ν.toMeasure] fun σ =>
      (ν.toMeasure[X ∘ reindex (turn k) | face] σ : ℂ)) :
    carry hν w = borel k X := by
  let Y := X ∘ reindex (Positive.Transfer.move k).symm
  have hY : Integrable Y ν.toMeasure := by
    rw [law_eq hν]
    exact (Positive.Cross.backward k).integrable_comp_of_integrable
      (hX.integrable Positive.Transfer.law)
  have he : X ∘ reindex (turn k) = Y ∘ reindex (turn 0) := by
    funext σ
    apply congrArg X
    funext y
    change σ (turn k y) = σ (turn 0 ((Positive.Transfer.move k).symm y))
    apply congrArg σ
    funext i
    fin_cases i <;> simp [turn_apply,Positive.Transfer.move,sub_eq_add_neg]
    omega
  rw [he] at hw
  have hp := (back_preserving hν).quasiMeasurePreserving
  apply Lp.ext
  refine EventuallyEq.trans ?_ (borel_zero hX k).symm
  filter_upwards [carry_ae hν w,hp.ae_eq_comp hw,hp.ae_eq_comp (turned_condExp hν hY)]
    with σ hσ h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [hσ,h₁,Complex.ofReal_re,h₂]
  have e : reindex (turn 0) (reindex (turn 0).symm σ) = σ := by
    funext x
    change σ ((turn 0).symm (turn 0 x)) = σ x
    rw [Equiv.symm_apply_apply]
  rw [e]
  rfl

open Equator.Rigid.Special.Axis.Dilation.Reality (rows whole limit_vector)

local notation "H₀" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => Reality.plane hν (nested_le U hW) ht

include hu in
theorem read_vector {P : Selection.Threshold.Fiber} {j : P.E → H₀} (hj : Realizes Θ P j)
    {x y : H₀} {v : Ultra.sections (family ν)}
    {X : ℕ → Observable} (hX : ∀ i, IsBoundedObservable (X i))
    {N k : ℕ → ℕ} {u : ℝ} (hk : Tendsto (fun i => (k i:ℝ)/N i) U (𝓝 u))
    (hy : toWhole hν hW ht y = Ultra.vector U v)
    (hv : ∀ᶠ i in atTop, ⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
      (ν.toMeasure[X i ∘ reindex (turn (k i)) | face] σ : ℂ))
    (hx : Reading (frame hν hW ht hj) N j X u x) : y = x := by
  have hy' : (Θ).act y = y := by
    apply (toWhole hν hW ht).injective
    rw [toWhole_real,hy,limit_vector]
    apply Ultra.vector_eq
    filter_upwards [hv.filter_mono hu] with i hi
    change (whole ν).act (v.val i) = v.val i
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [Reality.square_ae ν.toMeasure (v.val i).val,hi] with σ hσ he
    exact hσ.trans (by rw [he,Complex.conj_ofReal])
  obtain ⟨b,rfl⟩ := hj.onto y hy'
  obtain ⟨a,rfl,ha⟩ := hx
  let A := frame hν hW ht hj
  have hb : Tendsto (fun i => dist (borel (k i) (X i)) (A.lift i b)) U (𝓝 0) := by
    refine (reading_close hν ht hy).congr' ?_
    filter_upwards [hv.filter_mono hu] with i hi
    rw [carry_borel hν (hX i) hi]
    rfl
  have he := hb.add (ha k hk)
  rw [add_zero] at he
  have hnorm : ‖b-a‖ = 0 := by
    refine tendsto_nhds_unique (A.norm (b-a)) (squeeze_zero (fun _ => norm_nonneg _) ?_ he)
    intro i
    rw [map_sub,← dist_eq_norm,dist_comm (borel _ _) (A.lift i b)]
    exact dist_triangle _ _ _
  exact congrArg j (sub_eq_zero.mp (norm_eq_zero.mp hnorm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
