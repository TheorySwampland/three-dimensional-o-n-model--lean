module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Image.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Vacuum

/-! Read a finite table in the stationary sector. A constant
always gives the vacuum, independently of the radius. -/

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

variable {E : Submodule ℝ (Hall K v.Δ)} [FiniteDimensional ℝ E]
    (h : Sector E p) (e : E ≃ₗ[ℝ] F) {C : ℝ}

open Stress.Shear.Positive (vacuum)

theorem word_expand (x : Spectrum.Base β L q) (g : Word A n → ℝ) :
    word x n ((Hilbert.tests q).expand (box n) g) = g :=
  funext ((Hilbert.sample q x.strict).average_expand (show box n ⊆ box n from le_rfl) g)

def table (n : ℕ) : (Word A n → ℝ) →ₗ[ℝ] F :=
  (read v s hg h e n).comp (Meet.Correction.expand (Hilbert.tests q) (box n)).toLinearMap

theorem table_apply (g : Word A n → ℝ) :
    table v s hg h e n g = read v s hg h e n ((Hilbert.tests q).expand (box n) g) := by
  exact congrArg (read v s hg h e n) (Meet.Correction.expand_apply (Hilbert.tests q) g)

theorem table_enlarge (hn : n ≤ N) (g : Word A n → ℝ) :
    table v s hg h e n g ∈ LinearMap.range (table v s hg h e N) := by
  let X := (Hilbert.tests q).expand (box n) g
  have ht : FixedOn x.strict n X := Carrier.Balance.fixed_expand x.strict g
  have hu : FixedOn x.strict N X := fun r hr => ht r (hn.trans hr)
  refine ⟨word x N X,?_⟩
  rw [table_apply,← expand_word hu,read_consistent v s hg h e hn ht,table_apply]

theorem column_one (n : ℕ) :
    column v s hg n (Hilbert.tests q).one = vacuum K v.Δ := by
  have hw : word x n (Hilbert.tests q).one = fun _ => 1 :=
    funext ((Hilbert.sample q x.strict).average_one (box n))
  rw [column_apply,hw,Spherical.Heat.read]
  apply Spherical.constant_image
  apply Lp.ext
  filter_upwards [Spherical.Heat.represents hg (v.cylinder (n := n) (fun _ => 1)),
    Stress.Shear.Net.Law.constant_ae v.μ] with ω hx hy
  rw [hx,hy]
  simp only [mean,one_mul,Letter.Packet.Field.Image.weight_total]

theorem read_one (hv : vacuum K v.Δ ∈ Eᗮ) (n : ℕ) :
    read v s hg h e n (Hilbert.tests q).one = 0 := by
  rw [read_zero,column_one]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
