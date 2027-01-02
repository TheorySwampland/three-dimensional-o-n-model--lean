module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Match
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The joint report and its inserted reading use the same enlarged table. Apply the two truncations before moving them through the free-box comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel Expansion)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Density.Outward (Forecast Place)
open Survey (shell axis thickness Index)
open Locality (ceiling)
open scoped Classical Topology

variable {A X : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m C N s j M k r g : ℕ} {c : Site} {K : Channel (width m) A}
    {U : ℤ → Expansion ℕ A X} {mark : Fin 2 → A → ℝ} {p : List Signal.Mark}
    {J K₀ L W ε H Z R σ D : ℝ}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
local notation "Y₀" => shell m g (thickness 4 j)
local notation "S₀" => domain m (C*j)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "G₀" => Profile.test U s (-(j:ℤ)) (S := Survey.sites K Y₀ p)

variable (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ domain m (C*j))
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ domain m (C*j))
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

set_option maxHeartbeats 1500000 in
def Replaced {S : Finset Site} (h : Survey.sites K Y₀ p ⊆ S)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) (k r : ℕ) (σ J ε : ℝ) : Prop :=
  let Q := table hb S x
  let T := Survey.panel K Y₀ mark p
  let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
  let O := TreeJet.report (Density.Still.channel h) (Density.Still.values T G x T.legs)
  let O' := TreeJet.report (Density.Still.channel h)
    (Density.Still.clipped T G x T.legs J ε k j)
  let Z := Relay.center Q (V x y ∘ crop hv)
  let Z' := Relay.center Q ((Relay.Truncate.cut k (exp (σ*j)) ∘ V x y) ∘ crop hv)
  testNorm k 1 (Q.law (O * Z) - Q.law (O' * Z')) ≤ exp (-(r:ℝ)*j)

set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
include h hv hc

theorem magnetic_bound (hC : 1 ≤ C) (hH : 3 ≤ H) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hR : 1 ≤ R)
    (hscale : Fee.Scale j p.length M r J K₀ L W ε)
    (u : Placed m N (C*j) (Locality.start m j) 0) (hr : Expense.Record K g j p)
    (ho : Puncture.Outside K Y₀ mark p U s j V x y c k r)
    (hclip : Replaced (mark := mark) (m := m) (g := g) (K := K) (p := p)
      (j := j) (U := U) (s := s) (c := c) (S := S₀) hb h hv V x y k r σ J ε)
    (ht : let Q := table (U := U) hb S₀ x
          let F := (Relay.Truncate.cut k (exp (σ*j)) ∘ V x y) ∘
            crop (V := S₀) (W := box (j^2)) (z := c) hv
          Projection.Cut (C := C) (j := j) K Q N k p.length c ε J
            (Locality.ceiling H J) Z r R F) :
    testNorm k 1 (Puncture.magnetic T₀ U s j V x y c) ≤
      exp (Fee.total J K₀ L*W)*(‖c‖^3)⁻¹*(R/‖c‖)^Gap.exponent k + exp (-(M:ℝ)*j) := by
  have h₀ := Puncture.outside_read (S := S₀) (m := m) (c := c) (U := U) (j := j) hb K Y₀ mark p h hv V x y hc k r ho
  have h₁ := ht _ (Locality.clipped (C := C) (m := m) (j := j) (g := g) (w := p) (K := K) u hr hC h hb x mark hscale.clipped hH he.1 he.2 k Z)
  have hn := zero_le_one.trans hR
  simpa only [one_mul] using hscale.payment (b := (‖c‖^3)⁻¹) (g := (R/‖c‖)^Gap.exponent k) (by positivity)
    (Real.rpow_nonneg (div_nonneg hn (norm_nonneg c)) _) (hscale.unit k) h₀ hclip h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response
end
