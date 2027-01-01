module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Initial

/-! Use the given finite law for every moving letter column. An orthogonal base retains its original column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Signed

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

def fromScene (w : Packet.Scene x R κ) : Scene x R κ :=
  ⟨w.μ,w.Δ,w.W,w.a,w.u,w.wide,w.actual,w.margin,w.narrow,w.floor,
    w.conformal,Spherical.SignedLaw.of_orthogonal w.orthogonal,w.separated,w.equivariant,w.contract⟩

def inside (n : ℕ) : Hilbert q →ₗ[ℝ] Inner v.μ 0 (ball n) where
  toFun V := Spherical.Heat.vector hg (v.cylinder (word x n V))
  map_add' U V := by
    apply vector_add
    intro ω
    simp only [mean,Packet.Scene.word,map_add,add_mul,sum_add_distrib]
  map_smul' a V := by
    apply vector_smul
    intro ω
    simp only [mean,Packet.Scene.word,map_smul,smul_eq_mul,mul_sum,mul_assoc]
    rfl

def column (n : ℕ) : Hilbert q →ₗ[ℝ] Hall K v.Δ :=
  (inward s 0 (ball n)).toLinearMap.comp (inside v hg n)

theorem column_apply (n : ℕ) (V : Hilbert q) :
    column v s hg n V = Spherical.Heat.read s hg (v.cylinder (word x n V)) := rfl

theorem column_norm (h : FixedOn x.strict n V) :
    ‖column v s hg n V‖ ≤ ‖V‖ := by
  have ht := (Spherical.Heat.read_norm s hg (v.cylinder (word x n V))).trans
    (mean_norm v.actual.draw (by decide : 0 < 2) n (word x n V))
  rw [← expand_word h] at ht
  simpa only [Nat.cast_ofNat,← toReal_eLpNorm,← Lp.norm_def] using! ht

theorem same_mean (h : FixedOn x.strict n V) (hn : n ≤ N) :
    mean v.W n (word x n V) = mean v.W N (word x N V) := by
  refine mean_refine v.W (box_subset hn) fun z => ?_
  have hh := (Hilbert.sample q x.strict).average_expand (box_subset hn) (word x n V) z
  rw [← expand_word h] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Signed
end
