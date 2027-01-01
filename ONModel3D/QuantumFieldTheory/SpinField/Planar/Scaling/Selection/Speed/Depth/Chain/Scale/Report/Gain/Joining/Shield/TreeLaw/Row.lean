module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Limit

/-! At a fixed distance below the price layer, all rows through the
first priced parent are unchanged. The corrected rules above it
are installed in their original order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

open Physical.Window (shortRows region)
open Recovery.Layer.Band.Tree (child)
open Experiment (Rows Sample)
open Filter
open scoped Topology

abbrev Rules (B : Type) [Fintype B] (m : ℕ) := ℕ → Site → Word B m → Law B

def mixed (H : Word B m → Law B) (K : Rules B m) (j : ℕ)
    (z : ℕ × Site) :=
  if z.1 ≤ j+1 then H else K (z.1-(j+2)) z.2

def Installs (H : Word B m → Law B) (K : Rules B m) (r : Rows L B) (k : ℕ) :=
  (∀ i ≤ k, ∀ z, r.rule i z = H) ∧ (∀ i z, r.rule (k+1+i) z = K i z)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem installed (a : Experiment.Sample B m) (H : Word B m → Law B) (K : Rules B m) :
    Installs H K (a.restart H K).rows a.depth := by
  refine ⟨fun i hi z => congrFun (a.original H K hi) z,fun i z => ?_⟩
  exact congrFun (Rows.replace_rule (k := a.depth) ((a.bottom H).original H a.depth) K i) z

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem row (L : Experiment.Layout m) (Λ : Finset Site) {j k : ℕ}
    {v : Rows ((region L Λ).grow (k+1)) B} {H : Word B m → Law B} {K : Rules B m}
    (hv : Installs H K v k) (hj : j < k) (z : ↥(L.grow (j+1)).nodes) :
    channel H (shortRows L Λ j k v H) z = mixed H K j z.val := by
  rcases z with ⟨⟨_|i,z⟩,hz⟩
  · exact (ite_eq_left (Nat.zero_le _)).symm
  change v.rule (k-j-1+1+i) z = if i+1 ≤ j+1 then H else K (i+1-(j+2)) z
  split
  · exact hv.1 _ (by omega) _
  rw [show k-j-1+1+i = k+1+(i+1-(j+2)) by omega]
  exact hv.2 _ _

variable {ι : Type*} {l : Filter ι} {Λ : ι → Finset Site} {k₀ : ι → ℕ}
    {j : ℕ} {v : ∀ i, Rows ((region L (Λ i)).grow (k₀ i+1)) B}
    {H : Word B m → Law B} {K : ι → Rules B m} {K' : Rules B m}
    {P₀ : (↥(L.grow (j+1)).leaf → Word B m) → ℝ}

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem converges (hi : ∀ᶠ i in l, Installs H (K i) (v i) (k₀ i))
    (hd : ∀ᶠ i in l, j < k₀ i)
    (hc : ∀ n z x y, Tendsto (fun i => (K i n z x).mass y) l (𝓝 ((K' n z x).mass y)))
    (hp : ∀ x, Tendsto (fun i => ∫ σ, ∏ z : ↥(L.grow (j+1)).leaf, ∏ d,
      (source (v i) H (k₀ i) j σ (child m z.val d)).mass (x z d) ∂ν.toMeasure) l
        (𝓝 (P₀ x))) :
    Converges ν H l (L.grow (j+1)) Λ
      (fun i => shortRows L (Λ i) j (k₀ i) (v i) H) P₀ (fun z => mixed H K' j z.val) := by
  constructor
  · intro x
    exact (hp x).congr' (.of_forall fun i => (origin ν L (Λ i) j (k₀ i) (v i) H x).symm)
  intro z x y
  have hm : Tendsto (fun i => (mixed H (K i) j z.val x).mass y) l
      (𝓝 ((mixed H K' j z.val x).mass y)) := by
    unfold mixed
    split
    · exact tendsto_const_nhds
    exact hc _ _ _ _
  refine hm.congr' ?_
  filter_upwards [hi,hd] with i hv hj
  rw [row L (Λ i) hv hj z]

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
