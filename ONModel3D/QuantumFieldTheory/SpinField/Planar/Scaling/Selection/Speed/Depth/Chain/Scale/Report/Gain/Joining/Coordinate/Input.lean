module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow

/-! Weak convergence of magnetic columns for each fixed box.
Both the real laws and the input table are allowed to vary. -/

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
open Packet (Scene)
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

theorem on_word (g : Word A n → ℝ) :
    column v s hg n ((Hilbert.tests q).expand (box n) g) =
      Spherical.Heat.read s hg (v.cylinder g) := by
  rw [column_apply,word_expand]

omit [l.IsCountablyGenerated] in
theorem table_bound (h : Words l q' q)
    {g : I → Word A n → ℝ} {f : Word A n → ℝ} (hf : Tendsto g l (𝓝 f)) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖Spherical.Heat.read (si i) (hi i) ((u i).cylinder (g i))‖ ≤ C := by
  have ht : Follows l q' q (fun i => (Hilbert.tests (q' i)).expand (box n) (g i))
      ((Hilbert.tests q).expand (box n) f) := follows_expand (tendsto_pi_nhds.mp hf)
  refine ⟨‖(Hilbert.tests q).expand (box n) f‖+1,?_⟩
  filter_upwards [(ht.norm h).eventually_le_const (lt_add_one _)] with i h₀
  rw [← on_word]
  exact (column_norm (u i) (si i) (hi i)
    (Carrier.Balance.fixed_expand (y i).strict (g i))).trans h₀

theorem weak_table (h : Words l q' q)
    (ht : Reflection.Tests l (fun i => (u i).μ) (fun i => (u i).W) v.μ v.W)
    (hd : Tendsto (fun i => (u i).Δ) l (𝓝 v.Δ))
    (hb : CompactBound l k (fun i => (u i).Δ))
    (hp : ∀ a b : Combination,
      Tendsto (fun i => ⟪labels (k i) (u i).Δ a,labels (k i) (u i).Δ b⟫) l
        (𝓝 ⟪labels K v.Δ a,labels K v.Δ b⟫))
    {g : I → Word A n → ℝ} {f : Word A n → ℝ} (hf : Tendsto g l (𝓝 f)) :
    Weak l (fun i => column (u i) (si i) (hi i) n
      ((Hilbert.tests (q' i)).expand (box n) (g i)))
      (column v s hg n ((Hilbert.tests q).expand (box n) f)) := by
  obtain ⟨C,hC⟩ := table_bound u si hi h hf
  have hw := ht.words hd hb s hg si hi hf (v.cylinder f)
    (fun i => (u i).cylinder (g i)) hC
  simp only [on_word]
  exact hw.weak s.conformal (.of_forall fun i => (si i).conformal) hb hp hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
