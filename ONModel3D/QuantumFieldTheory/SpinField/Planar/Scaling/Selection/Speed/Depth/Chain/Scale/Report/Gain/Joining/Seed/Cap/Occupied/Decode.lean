module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Build

/-! For a doubled reading only componentwise exchanges against
a fixed exterior product are required. Sum the finite exterior
partition after the exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Real (exp)
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Layer V} {h : Layer W}
  {R C L u H B : ℝ} {K j n : ℕ} {x : V}
  {c : Layer.Combine g h R C L}

variable (s : Step c x K j u) {P U : Portion g}

namespace Step

def Swap (P : Portion g) (φ : Pair g) (v : g.A) :=
  s.stage.Ready P.roots P.domain (g.graph x) (output c x) (φ.flip v)

theorem add {φ : Pair g} {I : Type} {Y : I → g.A} {S : Finset I}
    (h : ∀ i ∈ S, s.Swap P φ (Y i)) : s.Swap P φ (∑ i ∈ S, Y i) := by
  intro Z hZ hA i hi u' v' ht hv hd
  simp only [Debit.left,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.flip_apply,
    map_sum,LinearMap.sum_apply]
  exact sum_congr rfl fun k hk => h k hk Z hZ hA i hi u' v' ht hv hd

theorem first {φ : Pair g}
    (hh : ∀ t ∈ g.G.families U.domain, s.Swap P φ (∏ i ∈ t, g.graph x i)) :
    s.stage.Ready P.roots P.domain (g.graph x) (output c x)
      (φ.flip (partition g x U)) :=
  s.add hh

theorem second {φ : Pair g} (e : s.stage.Choice P.roots)
    (hh : ∀ t ∈ h.G.families (away h.H h.S e.occupied),
      s.Swap U φ.flip (s.fixed P e * ∏ i ∈ t, c.r.result (output c x) i)) :
    s.stage.Ready U.roots U.domain (g.graph x) (output c x)
      (φ (s.stage.output P.domain (g.graph x) (output c x) e)) := by
  rw [s.next_eq,next,Gas.partition,mul_sum]
  exact s.add hh

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Compare each pair of remaining compatible families after the
two marked selections. The charge already includes both selected
parts, so the remaining readout is on the actual parent gas. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Real (exp)
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Layer V} {h : Layer W}
  {R C L u H B : ℝ} {K j n : ℕ} {x : V}
  {c : Layer.Combine g h R C L}

variable (s : Step c x K j u) {P U : Portion g}

namespace Step

def Decode (P U : Portion g) (φ : Pair g)
    (e : s.stage.Choice P.roots) (f : s.stage.Choice U.roots) (y : W) (ψ : Pair h) :=
  ∀ S ∈ h.G.families (away h.H h.S e.occupied),
    ∀ T ∈ h.G.families (away h.H h.S f.occupied),
    φ (s.fixed P e * ∏ i ∈ S, c.r.result (output c x) i)
      (s.fixed U f * ∏ i ∈ T, c.r.result (output c x) i) =
    ψ (∏ i ∈ S, h.graph y i) (∏ i ∈ T, h.graph y i)

theorem decode {φ : Pair g} {ψ : Pair h} {y : W}
    {e : s.stage.Choice P.roots} {f : s.stage.Choice U.roots}
    (hd : s.Decode P U φ e f y ψ) :
    φ (s.stage.output P.domain (g.graph x) (output c x) e)
      (s.stage.output U.domain (g.graph x) (output c x) f) =
      ψ (partition h y (Portion.all h e.occupied)) (partition h y (Portion.all h f.occupied)) := by
  rw [s.next_eq,s.next_eq]
  simp only [next,partition,Portion.all,Gas.partition,mul_sum,map_sum,LinearMap.sum_apply]
  exact sum_congr rfl fun T hT => sum_congr rfl fun S hS => hd S hS T hT

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
