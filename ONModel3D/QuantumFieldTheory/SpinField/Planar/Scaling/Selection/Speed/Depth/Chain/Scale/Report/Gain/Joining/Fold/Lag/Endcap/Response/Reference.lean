module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Ambient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the true two-point normalizer on both unshifted reference legs, then charge its centered insertion to the same spatial estimate as the word. -/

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
local notation "Q₀" => TreeJet.table hb S₀ x
local notation "F₀" => V x y ∘ crop hv
local notation "F₁" => (Relay.Truncate.cut k (exp (σ*j)) ∘ V x y) ∘ crop hv

variable {hK : Meet.Mixing.Interior K} (i : Index p)
variable (a : Place m C j (p.get i).2.1 0) (b : Place m C j (p.get i).2.1 (axis (p.get i).2.1))
local notation "O" => Locality.pair mark U s x a b

set_option maxHeartbeats 4200000
set_option maxRecDepth 6144
include h hv hc

theorem reference_bound (he : ε ∈ Set.Ioc (0:ℝ) 1) (hN : 3 ≤ N) (hR : 1 ≤ R)
    (hscale : Fee.Scale j p.length M r J K₀ L W ε)
    (u : Placed m N (C*j) (Locality.start m j) 0)
    (ha : Forecast hK mark hb x k ε H (Z+H+1) a)
    (hb' : Forecast hK mark hb x k ε H (Z+H+1) b)
    (hp : 0 < Profile.base (Profile.test U s (-(j:ℤ)) (pairTest mark (p.get i).2.1)))
    (hD : D ≤ exp W)
    (hw : testNorm k 1 ((T₀).series G₀ x) ≤ D*exp (ε*j)*K₀^(p.length+1))
    (hr : Returns (j := j) (S := S₀) (table hb S₀ x) (V x y) k σ (2*H+1) r)
    (ht : let Q := table (U := U) hb S₀ x
          let F := (Relay.Truncate.cut k (exp (σ*j)) ∘ V x y) ∘
            crop (V := S₀) (W := box (j^2)) (z := c) hv
          Projection.Cut (C := C) (j := j) K Q N k p.length c ε J
            (Locality.ceiling H J) Z r R F) :
    testNorm k 1 (PowerSeries.C (1/2:ℝ)*(T₀).series G₀ x *
      Puncture.reference T₀ U s j V x y c i) ≤
      exp (Fee.total J K₀ L*W)*(‖c‖^3)⁻¹*(R/‖c‖)^Gap.exponent k + exp (-(M:ℝ)*j) := by
  have h₀ := (Puncture.Axial.exposure (S := S₀) (Y := Y₀) (p := p) (c := c) (K := K)
    (U := U) (mark := mark) hb hc h hv V x y i hp a.point b.point).2
  change (Q₀).law (O * Relay.center Q₀ F₀) = _ at h₀
  have hclip := hr hv O (Locality.pair_le a b he.1 he.2 ha hb')
  have h₁ := ht _ (Locality.both u hN a b ha hb' hscale.clipped p.length)
  have hn := zero_le_one.trans hR
  have hw' := Fee.multiplier hscale.word hscale.count hscale.small hD hw
  rw [← h₀]
  exact hscale.payment (b := (‖c‖^3)⁻¹) (g := (R/‖c‖)^Gap.exponent k) (by positivity) (Real.rpow_nonneg (div_nonneg hn (norm_nonneg c)) _)
    hw' (by rw [sub_self,map_zero]; exact (exp_pos _).le) hclip h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response
end
