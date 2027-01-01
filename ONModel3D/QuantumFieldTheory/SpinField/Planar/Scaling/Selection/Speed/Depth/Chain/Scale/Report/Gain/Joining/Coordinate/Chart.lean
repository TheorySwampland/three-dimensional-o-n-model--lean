module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Signed.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Varies
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Chart

/-! A fixed family of dual labels controls all tests, including
varying inputs. Each chart is allowed to use its own radial space. -/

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

open Network.Flow.Cut (Combination)
open Spherical (labels Weak CompactBound)
open Carrier.Contact (Follows Words follows_expand)

variable {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    {q' : I → Letters A} {y : ∀ i, Spectrum.Base β L (q' i)}
    {k : I → Kernel 2} {G' : I → Reference.Source} {R' : Spacing} {κ' : ℝ}
    (u : ∀ i, Scene (y i) R' κ') (si : ∀ i, Data (u i).μ (k i) (u i).Δ)
    (hi : ∀ i, Reference.Generates (G' i) (u i).μ)

open Spherical (Strong Motion)

variable {j : ℕ} {p₀ : ℝ}
    {E : Submodule ℝ (Hall K v.Δ)} {E' : ∀ i, Submodule ℝ (Hall (k i) (u i).Δ)}
    [FiniteDimensional ℝ E] [∀ i, FiniteDimensional ℝ (E' i)]
    (h : Sector E p₀) (h' : ∀ i, Sector (E' i) p)
    {e : E ≃ₗ[ℝ] (Fin j → ℝ)} {ei : ∀ i, E' i ≃ₗ[ℝ] (Fin j → ℝ)}
    {a : Fin j → Combination}

variable {C : ℝ}

theorem varies_of_chart (hp : Words l q' q)
    (ht : Reflection.Tests l (fun i => (u i).μ) (fun i => (u i).W) v.μ v.W)
    (hm : Motion l (fun i => (u i).μ) k (fun i => (u i).Δ) v.μ K v.Δ)
    (hb : CompactBound l k (fun i => (u i).Δ))
    (hz : Gap l k (fun i => (u i).Δ) K v.Δ p) (h₀ : p₀ ≤ p)
    (r : Spherical.Rank.Chart E a C) (ri : ∀ i, Spherical.Rank.Chart (E' i) a C)
    (hs : ∀ t, Strong l (fun i => (E' i).starProjection (labels (k i) (u i).Δ (a t)))
      (E.starProjection (labels K v.Δ (a t)))) :
    Varies l (Signed.read v s hg h r.coord)
      (fun i => Signed.read (u i) (si i) (hi i) (h' i) (ri i).coord) := by
  intro n g f hf
  have hr : Rows r.coord a := rows_of_probe r.law
  have hr' (i : I) : Rows (ri i).coord a := rows_of_probe (ri i).law
  have hv := Signed.weak_table v s hg u si hi hp ht hm.exponent hb hm.pair hf
  simp only [Signed.read_apply]
  exact read_rows s si h h' hm hz h₀ (radius_one n) hr hr' hs hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
