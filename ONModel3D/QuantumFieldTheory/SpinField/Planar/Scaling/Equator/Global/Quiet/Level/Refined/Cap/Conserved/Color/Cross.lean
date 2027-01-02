module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Measure
import Mathlib.Tactic.Linarith

/-! Every vector in the closed single-colour space has zero pairing with an opposite-colour word, in particular with the two different magnetic components on any separated shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension magneticExtension_spin)
open Stress.Geometry
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus.Symmetry (Internal factor factor_append kernel_sign)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} {m i : Fin 2} {n k : ℕ}
    {x : Point 2} {y : Config 2 n} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


include s h

theorem gram {l : Fin n → Fin 2} (hl : factor mirror l = -1)
    (hy : Good y) {u : Space G₀ Δ} (hu : u ∈ Visibility.monochrome Q Δ) :
    ⟪u,state G₀ Δ l y⟫ = 0 := by
  let L := innerSL ℝ (state G₀ Δ l y)
  have hs : Visibility.monochrome Q Δ ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro _ ⟨k,z,hz,rfl⟩
    let p : Fin k → Fin 2 := fun _ => 0
    change ⟪state G₀ Δ l y,state G₀ Δ p z⟫ = 0
    rw [inner_state s.geometry.conformal _ hy _ hz,pairing]
    apply mul_eq_zero_of_right
    apply zero s h _ ((hy.word l).joint_distinct (hz.word p))
    change factor mirror (Fin.append l p) = -1
    rw [factor_append,hl,factor_zero,neg_one_mul]
  rw [real_inner_comm]
  exact hs hu

theorem read {l : Fin n → Fin 2} (hl : factor mirror l = -1)
    (x : Point 2) (y : Config 2 n) {u : Space G₀ Δ} (hu : u ∈ Visibility.monochrome Q Δ)
    (d : ℝ) : Flux.read G₀ Δ d l x y u = 0 := by
  by_cases hi : Function.Injective (Fin.cons x y)
  · let r := (Stress.Insertion.Radial.Mirror.has_scale hi).choose
    obtain ⟨hr,he⟩ := (Stress.Insertion.Radial.Mirror.has_scale hi).choose_spec
    have hz : Good (inversion ∘ magnify r (x,y)) :=
      (external l (magnify_injective (p := (x,y)) hr (Fin.cons_injective_iff.mp hi).2) he).good
    rw [Flux.read,dite_eq_left hi,Flux.sample,innerSL_apply_apply,real_inner_smul_left,
      Stress.Multiple.Expansion.outerState,real_inner_smul_left,real_inner_comm,gram s h hl hz hu,
      mul_zero,mul_zero]
  rw [Flux.read,dite_eq_right hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color
end
