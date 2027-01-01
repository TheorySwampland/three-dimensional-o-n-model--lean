module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System

/-! Use the same field law for every energy in the comparison. A packet
agrees exactly on the band and keeps the true energy of its central mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)

theorem physical {Q : FieldLaw 2} (s : System Q Δ) :
    MagneticLaw (normalizedLaw Q) (normalizedKernel Q) Δ :=
  ⟨s.regular.products,s.normalized,s.moments,s.geometry.conformal,s.geometry.bounded⟩

structure Packet (A : Table ι) (G : ScalarStressKernel 2 (Fin 2)) (Δ p d : ℝ)
    (v : Space G Δ) : Prop where
  valid : A.valid
  mode : Eigen G Δ d v
  band : Table.vector G Δ A - v ∈ (Band G Δ p)ᗮ

variable {G : ScalarStressKernel 2 (Fin 2)} {z : Space G Δ}

theorem Packet.three (h : Packet A G Δ p 3 z) : A.Represents G Δ p z :=
  ⟨h.valid,h.mode,h.band⟩

theorem packet (hc : G.IsConformal (fun _ => Δ))
    (hf : FiniteDimensional ℝ (Band G Δ p)) (hz : Eigen G Δ d z) :
    ∃ N : ℕ, ∃ T : Table (Fin N), Packet T G Δ p d z := by
  obtain ⟨N,a,c,h⟩ := representative hc hf z
  exact ⟨N,Table.ofWords a c,Table.ofWords_valid _ _,hz,h⟩

theorem symmetric (hc : G.IsConformal (fun _ => Δ))
    (hf : FiniteDimensional ℝ (Band G Δ p)) (V : Family (Space G Δ))
    (hs : ∀ i j, V i j = V j i) (hv : ∀ i j, Eigen G Δ d (V i j)) :
    ∃ (α : Type) (_ : Fintype α) (T : Family (Table α)), (∀ i j, T i j = T j i) ∧
      ∀ i j, Packet (T i j) G Δ p d (V i j) := by
  choose N T h using fun k : Fin 3 × Fin 3 => packet hc hf (hv k.1 k.2)
  refine ⟨Σ k, Fin (N k),inferInstance,fun i j => Table.select T (min i j,max i j),?_,?_⟩
  · intro i j
    simp only [min_comm i j,max_comm i j]
  intro i j
  refine ⟨fun k => (h k.1).valid k.2,hv i j,?_⟩
  rw [Table.vector_select]
  have he : V (min i j) (max i j) = V i j := by
    rcases le_total i j with hi|hi
    · rw [min_eq_left hi,max_eq_right hi]
    rw [min_eq_right hi,max_eq_left hi,hs]
  exact he ▸ (h (min i j,max i j)).band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
