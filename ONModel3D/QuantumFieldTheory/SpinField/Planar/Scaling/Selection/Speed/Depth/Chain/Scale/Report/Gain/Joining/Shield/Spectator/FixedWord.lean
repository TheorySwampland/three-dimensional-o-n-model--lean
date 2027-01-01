module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Blocks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed template may be sampled inside any open region with a uniform buffer around each of its distinct points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open NonGaussian.Threshold (axial axial_pos axial_antitone boxDensity boxSum_mono)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth growth_of_contact)
open Equator.Rigid (axialUnit axialUnit_exact)
open Stress.Fixed
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous hole)
open Thermal.Dose (arm)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Spacing}
    {α C L H : ℝ} {q m : ℕ}

open Stress.Fixed.Construction.ContactGrid (spinWord)
open QFTInfra.Foundation (Point)
open Speed.Depth.Radial.Magnetic.Word
variable {P D : Set Site} {F : Observable} {K : ℝ} {n : ℕ}

open Network.Eliminate (Label sampleMesh)
open Network.Eliminate.Sample (innerWord outerWord innerWord_apply sites outsideSites)
open Stress (position)
open Collision (cell)
open Stress.Insertion.Radial (Word)
variable {R : Spacing} {u v : ℝ} {a : ℕ → Spacing}

theorem fixed_word (hν : IsFreeBoundaryState betaChi ν)
    (ha : Vanishing a) (x : Fin n → Point 2) (hx : Function.Injective x)
    (d : Fin n → Fin 2) (J : ℕ → Set Site)
    (hs : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
      ∀ y : Site, dist (position (a k) y) (x i) < 2*t → y ∈ J k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop,
      Local ν (J k) (spinWord (axialUnit hν) (a k) d (Collision.cell (a k) ∘ x)) D := by
  have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), Pairwise fun i j => 2*(t+t) ≤ dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ h' => (h' h).elim
    have hh := dist_pos.mpr (hx.ne h)
    exact (((hz.add hz).const_mul 2).eventually_le_const (by simpa using hh)).mono
      fun _ h₁ _ => h₁
  have ht₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht₁,ht₂,ht₃⟩ := (ht₀.and
    ((hz.eventually_le_const zero_lt_one).and (hd.and (eventually_all.mpr hs)))).exists
  have ht' : 0 < t := ht
  let r : Spacing := ⟨t,ht'⟩
  obtain ⟨K,hK,hk⟩ := uniform_arm hν
    (show 1 ≤ 2/t from (le_div_iff₀ ht').mpr (by change t ≤ 1 at ht₁; linarith))
  let o := fun k => Collision.cell (a k) ∘ x
  have ho (i) : Tendsto (fun k => position (a k) (o k i)) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mp (Equator.Magnetic.rounded_limit ha (Y := fun _ => x) tendsto_const_nhds) i
  have hb : Vanishing (fun i => Zoom.lens r (a i)) := by
    have hh := ha.const_mul r.val⁻¹
    rwa [mul_zero] at hh
  refine ⟨K^n,pow_nonneg hK.le _,?_⟩
  filter_upwards [Zoom.cells_fit ha (fun _ => r) ho,
    Zoom.cells_away (O := ∅) (r := fun _ => r) ha ho ht₂ (by simp),
    eventually_all.mpr ht₃,(Zoom.lens_grows ha r).eventually_ge_atTop 5,
    hb.eventually_le_const zero_lt_one] with k hfit hsep hin hq hl
  have hq' : Zoom.cellRadius r (a k) = ⌊r.val * (a k).val⁻¹⌋₊ := by
    rw [Zoom.cellRadius,meshRadius_eq_floor hl]
    change ⌊(r.val⁻¹ * (a k).val)⁻¹⌋₊ = _
    rw [mul_inv,inv_inv]
  exact replace_word hν (o k) d (lt_of_lt_of_le (by decide : 0 < 5) hq) hsep.1
    (fun i y hy => hin i y (hfit i _ hy)) (hk _ _ hq (mesh_ratio _ r ht₁
      (le_trans (by decide : 1 ≤ 5) hq) hq'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
