module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Spectrum
import Mathlib.Tactic.Ring

/-! Choose an independent radial chart around each marked leg. The recentered exterior word, its normalization and its contour rotate together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective size_frame)
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (exterior)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {n k : ℕ} {m : Fin 2} {y : Config 2 (n+1)}
    {i : Fin (n+1)} {B : Tensor} {p : Point 2}
    {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


structure Place (y : Config 2 (n+1)) (i : Fin (n+1)) where
  scale : ℝ
  point : Config 2 n
  pos : 0 < scale
  good : Good point
  moved : Flux.move scale (y i) ∘ y ∘ Equiv.swap 0 i = exterior point

theorem exists_place (hy : Function.Injective y) (i : Fin (n+1)) : Nonempty (Place y i) := by
  obtain ⟨t,z,ht,hz,he⟩ := Flux.recenter hy i
  exact ⟨t,z,ht,hz,he⟩

variable (a : Place y i)

def Place.rotate (hB : B.transpose * B = 1) : Place (B.mulVec ∘ y) i where
  scale := a.scale
  point := B.mulVec ∘ a.point
  pos := a.pos
  good := a.good.spatial hB
  moved := by
    rw [Shell.exterior_frame hB,← a.moved]
    funext j
    simp only [Function.comp_apply,Flux.move,Matrix.mulVec_smul,Matrix.mulVec_sub]

def Place.cut := bell 4 0 ∘ Flux.move a.scale (y i)

theorem Place.center :
    Captures (bell 4 0) (Flux.move a.scale (y i) ∘ y ∘ Equiv.swap 0 i) 0 := by
  rw [a.moved]
  exact interior_bell a.good

theorem Place.captures : Captures a.cut y i := by
  have h := Flux.pull a.pos (y i) (Equiv.swap 0 i) 0 a.center
  rw [Equiv.swap_apply_left] at h
  exact h

def label (m : Fin 2) (n : ℕ) : Fin n → Fin 2 := fun _ => m

theorem label_cons (m : Fin 2) (n : ℕ) : Fin.cons m (label m n) = label m (n+1) := by
  funext j
  cases j using Fin.cases <;> simp [label]

def term (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (k : ℕ) (m : Fin 2) (a : Place y i)
    (w : Space G Δ) : ℝ :=
  a.scale^(((n+1:ℕ):ℝ)*Δ) * (a.scale^k * (Stress.Insertion.Radial.size Δ a.point * ⟪w,state G Δ (label m n) a.point⟫))

theorem term_rotate (hc : G.IsConformal (fun _ => Δ))
    (k : ℕ) (m : Fin 2) (hB : B.transpose * B = 1) (w : Space G Δ) :
    term G Δ k m (a.rotate hB) w = term G Δ k m a (spatial G Δ B.transpose w) := by
  have ht := Ward.Spin.transpose hB
  simp only [term,Place.rotate,size_frame Δ hB,← spatial_state hc hB _ a.good,
    Thermal.Infrared.Energy.spatial_adjoint hc ht,Matrix.transpose_transpose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse
end
