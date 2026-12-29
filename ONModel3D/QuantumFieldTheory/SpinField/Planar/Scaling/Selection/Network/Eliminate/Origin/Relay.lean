module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time.Light.Plane (nested_le)
open Letter.Packet.Field.Radial (System interior inward)
open Recovery.Layer.Match.Sphere (unit)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {r N h : ℕ → ℕ} {R d u M C Δ : ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

private theorem height (hr : Tendsto r atTop atTop)
    (har : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    (hh : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 (R*u)) := by
  refine (har.mul hh).congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with i hi
  rw [mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr hi).ne']

private theorem distant (hr : Tendsto r atTop atTop) (hu : 4096 < u)
    (hh : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) atTop (𝓝 u)) :
    ∀ᶠ i in atTop, 64 * r i + 1 < h i := by
  filter_upwards [hr.eventually_gt_atTop 0,hh.eventually (eventually_ge_nhds hu)] with i hi hd
  rw [le_div_iff₀ (Nat.cast_pos.mpr hi)] at hd
  have : 4096*r i ≤ h i := by exact_mod_cast hd
  omega

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a)
    (q : Recovery.Plane.Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => Recovery.Strong.Mesh.field S (axialUnit hν) (a i)))
    (hl : Tendsto (fun i => law ν S (axialUnit hν) (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hJ : Function.Surjective (j q hν hS ha hl hn hu (nested_le U hW) ht he))
    (s : System Q Δ) (hr : Tendsto r atTop atTop)
    (har : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    (hR : 0 < R) (hs : R < 1/4096)
    (han : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 d)) (hd : d < 1/4)

include hν hS ha q hl hn hu hW ht he hJ s hr har hR hs han hd

theorem mirror {X : ∀ i, Wall.Test (r i)}
    (hM : 0 ≤ M) (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    {P : interior Q 0 unit} (hP : Presents ν (fun i => (X i).val) ρ π G N U P)
    (hu' : 2/R < u) (hh : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) atTop (𝓝 u)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in U, Shell.mirror ν (X i).val (h i) ≤
      ‖step Q Δ (2/R/u) (inward s 0 unit P)‖ + ε := by
  have hlarge : 4096 < u := lt_trans ((lt_div_iff₀ hR).mpr (by linarith only [hs])) hu'
  have hdel : 2 < R*u := by rw [mul_comm]; exact (div_lt_iff₀ hR).mp hu'

  let L : Spacing := ⟨R*u/2,div_pos (zero_lt_two.trans hdel) zero_lt_two⟩
  have hL : 1 ≤ L.val := by change 1 ≤ R*u/2; linarith only [hdel]
  have hL' : L.val < R*u := by change R*u/2 < R*u; linarith only [hdel]
  have hstep : 2/R/u = L.val⁻¹ := by
    change 2/R/u = (R*u/2)⁻¹
    rw [inv_div,div_mul_eq_div_div]
  have hc := height hr har hh
  have hw : ∀ᶠ i in atTop, N i < h i := by
    filter_upwards [han.eventually_lt hc (by linarith only [hd,hdel])] with i hi
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (a i).property).mp hi)
  obtain ⟨v,F,D,hD,hv⟩ := Face.sequence hν hr (distant hr hlarge hh) X hM hx
  have he' : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) atTop (𝓝 R) := by
    simpa only [he,Real.exp_neg] using har
  have hk := Outside.prepare hν hW hu (ht.mono_left hu) hr hR he' hlarge hh v F hD
    (hv.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.2.2⟩)
  rw [hstep]
  exact Face.mirror q hν hS ha hl hn hu hW ht he hJ s hc hL hL' hw
    (fun i => (X i).property.1) hP (hv.mono fun _ hi => ⟨hi.2.2.2.1,hi.2.2.2.2.1⟩) hk

/-- The signed middle-wall estimate and the physical vacuum sector
supply the same radial state for all the point rows and the full mirror. -/
theorem relay (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hprobe : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hC : 0 ≤ C) (hd' : R < d)
    (hwall : ∀ (X : ∀ i, Wall.Test (r i)) (M : ℝ), 0 ≤ M →
      (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M) →
      Signed ν (fun i => (X i).val) N (C*M)) :
    Sample.Response hν Q Δ a r (2/R) C := by
  intro X M hM hx S' h u hu' hh
  have hv : ∀ᶠ n in atTop, r n < N n := by
    filter_upwards [har.eventually_lt han hd'] with n hlt
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (a n).property).mp hlt)
  obtain ⟨P,hB,hP⟩ := (hwall X M hM hx).present hν (mul_nonneg hC hM) hv hS ha hl hn
    s (hR.trans hd') hd han q hu
  refine select hν hu X S' h hB ?_ (mirror hν hS ha q hl hn hu hW ht he hJ s hr har
    hR hs han hd hM hx hP hu' hh)
  intro v _
  exact Point.limit hν hS hp hQ ha hprobe hR (by linarith only [hs]) har X hM hx
    q hd han hu s hP v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin
end
