module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Record
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Apply a single distant estimate to the full word and separately to each of its two-point references. -/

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
    {G J K₀ L W ε H Z R σ D : ℝ}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
local notation "Y₀" => shell m g (thickness 4 j)
local notation "S₀" => domain m (C*j)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "G₀" => Profile.test U s (-(j:ℤ)) (S := Survey.sites K Y₀ p)


variable (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
local notation "Q₀" => TreeJet.table hb S₀ x

set_option maxHeartbeats 3600000
set_option maxRecDepth 6144
include hc

theorem both (hK : Meet.Mixing.Interior K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hN : 3 ≤ N) (hC : 1 ≤ C) (hH : 3 ≤ H) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hscale : Fee.Scale j p.length M r J K₀ L W ε)
    (hr : Expense.Record K g j p)
    (hl : 16*width m*(2*C)^4 ≤ Nat.sqrt (Contact.sizeBox m * width m^j))
    (hs : Projection.Reached (j := j) K U V s C N k G ε σ J (ceiling H J) Z r)
    (hf : ∀ d z, ∀ a : Place m C j d z, Forecast hK mark hb x k ε H (Z+H+1) a)
    (ht : Returns (S := S₀) (j := j) Q₀ (V x y) k σ (2*H+1) r)
    (hp : ∀ i : Index p, 0 < Profile.base (Profile.test U s (-(j:ℤ))
      (pairTest mark (p.get i).2.1)))
    (hD : D ≤ exp W) (hw : testNorm k 1 ((T₀).series G₀ x) ≤ D*exp (ε*j)*K₀^(p.length+1))
    (hR : 1 ≤ R) (hsize : (Locality.start m j:ℝ) ≤ R) (hfar : (200:ℝ)^(2*(k+1))*R ≤ ‖c‖)
    (hpos : ‖c‖ ≤ exp (G*j))
    (ho : Survey.sites K Y₀ p ⊆ S₀ → StatisticalMechanics.move c (box (j^2)) ⊆ S₀ →
      (∀ i : Index p, Puncture.distant g c (p.get i)) →
      Puncture.Outside K Y₀ mark p U s j V x y c k r)
    (hclip : ∀ e : Survey.sites K Y₀ p ⊆ S₀,
      ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ S₀,
      Replaced (mark := mark) (m := m) (g := g) (K := K) (p := p)
      (j := j) (U := U) (s := s) (c := c) (S := S₀) hb e hv V x y k r σ J ε) :
    let A₀ := exp (Fee.total J K₀ L*W)*(‖c‖^3)⁻¹*(R/‖c‖)^Gap.exponent k + exp (-(M:ℝ)*j)
    testNorm k 1 (Puncture.magnetic T₀ U s j V x y c) ≤ A₀ ∧
    ∀ i : Index p, testNorm k 1 (PowerSeries.C (1/2:ℝ)*(T₀).series G₀ x *
      Puncture.reference T₀ U s j V x y c i) ≤ A₀ := by
  have u := hs.1
  have h := Locality.sites u hr
  have hv := Locality.moved hpos hs.2.1
  have hdist := Locality.distant hr (hsize.trans ((le_mul_of_one_le_left
    (zero_le_one.trans hR) (one_le_pow₀ (by norm_num))).trans hfar))
  have hcut := hs.2.2 hb x y hx hy R hR hsize c hfar hpos hv p.length
  refine ⟨magnetic_bound (C := C) (m := m) (j := j) (g := g) (K := K) (p := p) (mark := mark)
    (c := c) (U := U) (s := s) hb hc h hv V x y hC hH he hR hscale u hr
    (ho h hv hdist) (hclip h hv) hcut,?_⟩
  intro i
  obtain ⟨a,b⟩ := (Density.Outward.either hr hl hC i).2.2
  have ha := hf _ _ a
  have hb' := hf _ _ b
  exact reference_bound (C := C) (m := m) (j := j) (g := g) (K := K) (p := p) (mark := mark)
    (c := c) (U := U) (s := s) hb hc h hv V x y i a b he hN hR hscale u ha hb' (hp i) hD hw
    ht hcut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response
end
