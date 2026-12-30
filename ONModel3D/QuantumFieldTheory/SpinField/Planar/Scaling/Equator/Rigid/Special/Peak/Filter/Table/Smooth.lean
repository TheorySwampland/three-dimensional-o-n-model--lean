module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Roll.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Line averages retain all finite-band scalar preparations. The limit
uses the scalar price alone, uniformly in the averaging radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor_mono borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open NonGaussian (betaChi)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit System)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {N q : ℕ → ℕ} {X Y : ℕ → Observable} {R : ℕ → ℝ} {a t U A : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {ν : Stress.Fixed.Construction.Mesh.Grid.Law}

open Roll (Fee)
open Equator.Peak.Wall.Width (output_injective)
attribute [local instance] InnerProductSpace.complexToReal

variable [CompleteSpace H] {Θ : Conjugation H}
local notation "T" => unitRadial J l p

def Smoothed (C : Frame P (u : Filter ℕ)) (R : ℕ → ℝ) (j : P.E → H)
    (Θ J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (a : ℝ) : Prop :=
  ∀ W : Submodule ℝ H, IsClosed (W : Set H) →
    (∀ X U, 0 < U → (∀ᶠ n in u, Fee (R n) U (X n)) → ∀ x,
      Represents C (fun n => ⌊R n⌋₊) j J l p a X x → x ∈ W) →
    ∀ x ∈ sublevel (unitRadial J l p) 3, Θ.act x = x → x ∈ W

omit [CompleteSpace H] in
private theorem compare (hν : IsFreeBoundaryState betaChi ν) (hs : Tendsto R u atTop)
    (hx : Represents C (fun i => ⌊R i⌋₊) j J l p a X x)
    (hy : Represents C (fun i => ⌊R i⌋₊) j J l p a Y y)
    (hp : Priced ↑u (fun i => room ⌊R i⌋₊) X U)
    (hq : Priced ↑u (fun i => ⌊R i⌋₊) Y A)
    (ht : 18 < t) (ha : a ≤ t) {D : ℝ}
    (he : ∀ᶠ i in u, ∀ q : ℕ, 18*⌊R i⌋₊ ≤ q → Shell.mirror ν (X i-Y i) q ≤ D) :
    ‖output J l p t (evolve J l p (a/t) (x-y))‖ ≤ D := by
  let N i := ⌊R i⌋₊
  have hn : Tendsto N u atTop := tendsto_nat_floor_atTop.comp hs
  have h₀ := radius_limit hn (by linarith : 0 < t)
  have h₁ : Tendsto (fun i => ((18*N i:ℕ):ℝ)/N i) u (𝓝 18) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_one] using
      (Shift.self_ratio hn).const_mul 18
  have hv := hx.sub hy (hp.mono fun _ h => h.1) (hq.mono fun _ h => h.1)
  refine le_of_tendsto (hv.mirror hν hn ?_ (by linarith) ha h₀) ?_
  · filter_upwards [hp,hq] with i hi hj
    have hu : room ⌊R i⌋₊ ≤ ⌊R i⌋₊ := Nat.div_le_self _ _
    refine ⟨hi.1.sub hj.1,fun _ _ hh => ?_⟩
    exact congrArg₂ (·-·) (dependsOn_box_mono hu hi.2.1 hh) (hj.2.1 hh)
  filter_upwards [he,(time_order hn h₁ h₀ ht).1] with i hi hq'
  exact hi _ hq'.le

theorem smooth (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Tendsto R u atTop) (h : Labels C (fun n => ⌊R n⌋₊) j J l p a A)
    (hg : Generated C (fun n => ⌊R n⌋₊) j Θ J l p a) :
    Smoothed C R j Θ J l p a := by
  intro W hW hw
  refine hg W hW ?_
  intro X U hU hp x hx
  obtain ⟨D,hD,E,_,he⟩ := Roll.scaled hν ht hs hU
  let t := a+20
  have ha := h.positive
  have hat : a ≤ t := by unfold t; linarith
  have h₀ : 18 < t := by unfold t; linarith
  have hr : a/t ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos ha (ha.trans_le hat),div_le_one_of_le₀ hat (ha.trans_le hat).le⟩
  let B := ((Ray.plane J l p t).comp (evolve J l p (a/t))).restrictScalars ℝ
  have hi : Function.Injective B := by
    intro y z hyz
    have h₁ : evolve J l p (a/t) y = evolve J l p (a/t) z := output_injective h.heat t hyz
    exact sub_eq_zero.mp (h.heat.radial_injective hr (by rw [map_sub,h₁,sub_self]))
  refine weak_mem hi hW (A := A*D) (D := E) ?_
  intro δ hδ hδ'
  obtain ⟨Y,hy,hq,hd⟩ := he δ hδ hδ' X hp
  obtain ⟨y,hy',hr'⟩ := h.vector D hD Y hq
  exact ⟨y,hw Y _ (by positivity) hy y hr',hy',compare hν hs hx hr' hp hq h₀ hat hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table
end
