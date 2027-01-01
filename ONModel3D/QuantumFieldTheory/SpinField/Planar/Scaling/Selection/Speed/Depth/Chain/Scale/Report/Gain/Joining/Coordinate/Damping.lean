module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Local
import Mathlib.Tactic.Positivity

/-! The heat and tangent estimates may require different neighborhoods
for different orders. Intersect them only for the two orders used here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Letter.Packet.Field (Model mean mean_norm mean_refine)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus (Local)
open Spherical (Inner inward)
open Packet.Signed (Scene)
open Packet.Scene (word expand_word)
open Carrier.Balance (FixedOn)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (project)
open Critical.Cut (box_subset)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Reference.Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Spectrum.Base β L q} {κ : ℝ} {R : Spacing}
    {G : Reference.Source} {V : Hilbert q}
    (v : Scene x R κ) (s : Data v.μ K v.Δ) (hg : Reference.Generates G v.μ)

open Spherical.Permutation (sector)
open Meet.Restart.Tagged.Omit (Influence)


variable {I : Type} {l : Filter I} {z : I → Letters A} {y : ∀ i, Spectrum.Base β L (z i)}
    {k : I → Kernel 2} {G' : I → Reference.Source} {C d δ a : ℝ} {j : ℕ}
    (u : ∀ i, Scene (y i) R κ) (si : ∀ i, Data (u i).μ (k i) (u i).Δ)
    (hi : ∀ i, Reference.Generates (G' i) (u i).μ)

open Spherical (CompactBound Fourth Arbitrary)
open Network.Flow.Cut (Combination)

variable [Nonempty A] [l.IsCountablyGenerated] [l.NeBot]
    [∀ i, FiniteDimensional ℝ (Band (magneticExtension (k i)) (u i).Δ p)]
    [∀ i, FiniteDimensional ℝ (sector (si i) (u i).signed p)]
    {g : Fin N → Combination} {P : ℝ}
    (r : ∀ i, Spherical.Rank.Chart (sector (si i) (u i).signed p) g P)
    (hQ : Network.Flow.Spectrum Q Δ)
    (hb : CompactBound l k (fun i => (u i).Δ))
    (hm : Fourth l (fun i => (u i).μ))
    (hq : Arbitrary l k (fun i => (u i).Δ) Q Δ)
    (h : Decorrelation.Cuts l (fun i => (u i).μ)) (ha : a ≤ 1/2)
    (he : ∀ᶠ i in l, (u i).u = a) (hδ : 0 ≤ δ) (hs : (width m:ℝ)^3*δ^2 < 1)
    (hL : Influence L δ) (hp : 3 < p) (hκ : 0 < κ)

local notation "M₁" => fun i =>
  Signed.read (u i) (si i) (hi i) (sector_valid (u i) (si i) p) (Spherical.Rank.Chart.coord (r i))

include hQ hb hm hq h ha he hδ hs hL hp hκ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem moving_kernel (hw : 2 < (width m:ℝ)) (hj : 2 ≤ j) :
    ∃ n : ℕ, ∃ t > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ i in l,
      Damps (y i) (M₁ i) j n t E := by
  have h₀ : (0:ℝ) ≤ p := (by norm_num : (0:ℝ) ≤ 3).trans hp.le
  obtain ⟨C,hC,hc⟩ := Spherical.Heat.decay (R := R) (U := G') hQ
    (.of_forall fun i => ⟨hi i,si i⟩) hb hm hq hw h₀ (2*j) (by omega)
  obtain ⟨B,hB,d,hd,ht⟩ := tangent_decay u h ha he hδ hs hL hj
  obtain ⟨n,t,E,ht',hE,hr⟩ := Packet.Signed.rates hw R hκ hp hd hC hB
  refine ⟨n,t,ht',E,hE,?_⟩
  filter_upwards [hc,ht] with i hc' ht''
  exact kernel_bound (u i) (si i) (hi i) hr h₀ hC hE.le hj
    (hc' (si i) (hi i)) ht'' (Spherical.Rank.Chart.coord (r i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem moving_bound (hw : 2 < (width m:ℝ)) (hj : 2 ≤ j) (hP : 0 < P) :
    ∃ n : ℕ, ∃ t > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ i in l, LocalBound (y i) (M₁ i) j n t E := by
  obtain ⟨b,f,hf,H,hH,hh⟩ := moving_kernel u si hi r hQ hb hm hq h ha he hδ hs hL hp hκ hw
    (le_refl 2)
  obtain ⟨n,t,ht,E,hE,ht'⟩ := moving_kernel u si hi r hQ hb hm hq h ha he hδ hs hL hp hκ hw hj
  have hp' : 0 < P * 2^⌈p⌉₊ := by positivity
  refine ⟨max ⌈p⌉₊ (max b n),min f t,lt_min hf ht,_,hp'.trans_le
    (le_max_left _ (max H E)),?_⟩
  filter_upwards [hh,ht'] with i h₂ hk
  exact localBound (chart_bound (u i) (si i) (hi i) (sector_valid (u i) (si i) p)
    (r i) hP.le (Nat.le_ceil p)) h₂ hk hp'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
