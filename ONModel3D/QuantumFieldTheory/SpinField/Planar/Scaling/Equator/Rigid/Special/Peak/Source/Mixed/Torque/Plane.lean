module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shift the distant reading in tandem with the primary. The
same two-box estimate controls the residual, while both temporal
special charges vanish against the translated reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable)
open Stress (Tensor)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Thermal.Dose.Transport.Physical (Heats)
open Thermal.Exclusion.Detection.Mixing (Priced)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Radial.Forecast (Planes ofGrid)
open Radial.Vertical (tensor)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t) (K : Column g)
    {P : Fiber} [CompleteSpace P.E] {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {J : Conjugation H}
    {l : Flow (Motion H)} {N r q m : ℕ → ℕ} {b A B v D R : ℝ}
    {X Y Z : ℕ → Observable} {y : H}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))
    (hplanes : Planes C N j p) (hh : Heats J l p)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hX : Priced ↑u r X A)

local notation "E₀" => ofGrid g K hN hplanes hh hb hr hA hX
local notation "K₀" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

open Angular (secant)
open Source.Flux.Pole (reflect)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Stress.Fixed.Gap.Compact (productControl)

set_option maxHeartbeats 3000000 in
theorem plane (hx : PowerPrice u N X 3) (hd : 32*b < D) (hR : 2^14*D < R)
    (hy : Reading C N j Y R y) (hv : 0 < v)
    (hp : Tendsto (fun n => (q n:ℝ)/N n) u (𝓝 v)) (hY : Priced ↑u q Y B) (hsmall : 32*v ≤ R)
    (i : Fin 3) (hi : i ≠ 2) (hm : ∀ n, 0 < m n)
    (hm' : Tendsto (fun n => (m n:ℝ)/N n) u (𝓝 0)) (hz : PowerPrice u N (secant N m X i) 4)
    (hkx : ∀ y, charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y) K₀ (enlarge D) = 0)
    (hkz : ∀ {a : ℝ} {s : ℕ → ℕ} {M : ℝ} (ha : 0 < a)
      (hs : Tendsto (fun n => (s n:ℝ)/N n) u (𝓝 a)) (hM : 0 < M)
      (hZ : Priced ↑u s (secant N m X i) M), 32*a < D →
      ∀ y, charge ((ofGrid g K hN hplanes hh ha hs hM hZ).response R
        (Fin.elim0 : Fin 0 → Mark) 0 y) K₀ (enlarge D) = 0)
    (hmove : ∀ h > (0:ℝ), ∃ y', Reading C N j (fun n => shift (trip t h i n) (Y n)) R y') :
    charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y)
      (Probe.angular 2 i) (enlarge D) = 0 := by
  have hD : 0 < D := by linarith only [hb,hd]
  have hR₀ : 0 < R := by linarith only [hD,hR]
  let W : Box u g.a := reflect E₀ hR₀ hv hp hY
  obtain ⟨T,hT,he⟩ := original g K hN hplanes hh hb hr hA hX hd hR hy hv hp hY hsmall hR₀
  have h₀ : charge T K₀ (enlarge D) = 0 := (he _).trans (hkx y)
  have h₁ : 0 < D/64 := by positivity
  have h₂ : 32*(D/64) < D := by linarith
  have ht := radius_limit hplanes.top h₁
  obtain ⟨G,hG,he'⟩ := priced hplanes.top hx hm hm' hz h₁
  obtain ⟨L,hL,hcost⟩ := productControl hν Current.bounded_twist
  have hC : 0 ≤ L^3 * (G * W.bound * (2 * (K.M/(D/64)^3))) := by
    have hW := W.nonneg
    have hM := K.templates.size.2.2.1
    positivity
  rw [← he]
  refine vanish hD hT.balanced i hi h₀ hC ?_
  obtain ⟨M,hM,hZ⟩ := hz
  have hM' : 0 < M/(D/64)^4 := by positivity
  have hZ' := hZ _ h₁
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < D/4),he'] with h hhh hr'
  have hpos := hhh.1
  have hv' : ‖(h • QFTInfra.CFT.axis i : Point 2)‖ = h := by
    rw [norm_smul,QFTInfra.CFT.axis,Pi.norm_single,Real.norm_of_nonneg hpos.le,norm_one,mul_one]
  have hw : Tendsto (fun n => (hops t h n:ℝ) / N n) u (𝓝 h) :=
    Axis.Purity.Plate.count_ratio hN hpos g.tends
  have hw' : ∀ᶠ n in u, trip t h i n ∈ box ⌊R/4*N n⌋₊ := by
    filter_upwards [Angular.multiple_order hplanes.top hw 1 (by positivity : 0 < R/4)
      (by push_cast; linarith only [hR,hhh.2,hD])] with n hn
    rw [one_mul] at hn
    exact Cut.box_subset hn.le (Stress.Fixed.Gap.Tower.Secant.step_box ..)
  have ha := trip_limit g hpos i
  let W' := slide W (ha.mono_left g.large)
  have hf : Far D W' := by
    have hh' := norm_le_norm_sub_add W.point (-(h • QFTInfra.CFT.axis i : Point 2))
    rw [sub_neg_eq_add,add_comm W.point,norm_neg,hv'] at hh'
    have hW : ‖W.point‖ = 2*R := by
      change ‖Insertion.axisPoint R‖ = _
      rw [Insertion.axisPoint,Pi.norm_single,Real.norm_of_nonneg (by positivity)]
    change 10*v+8*D < ‖h • QFTInfra.CFT.axis i + W.point‖
    linarith only [hW,hh',hR,hsmall,hhh.2,hD]
  obtain ⟨y',hy'⟩ := hmove h hpos
  have hy'' : Tested E₀ R W' y' := slide_test E₀ hR₀ hv hp hY hsmall
    (ha.mono_left g.large) (horizontal t h hi) hw' hy'
  obtain ⟨U,hU,hu⟩ := record g K hN hplanes hh hb hr hA hX W' hf hv hd hR hy''
  obtain ⟨S,hS,hs⟩ := record g K hN hplanes hh h₁ ht hM' hZ' W' hf hv h₂ hR hy''
  refine ⟨U,S,hU.balanced,hS.balanced,(hu _).trans (hkx y'),
    (hs _).trans (hkz h₁ ht hM' hZ' h₂ y'),?_⟩
  let F := ofGrid g K hN hplanes hh h₁ ht (by positivity : 0 < G*h^2) (hr' _ hw)
  refine residual hcost hL hT ha (by rw [hv']; exact hhh.2) hU hS hf (Box.core F) rfl rfl rfl ?_
  intro n
  exact congrFun (Box.core_placed F) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
