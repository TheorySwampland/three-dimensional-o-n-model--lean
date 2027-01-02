module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Project
import Mathlib.Tactic.Positivity

/-! Separate the ordinary empty-core head from the initialized
crossing edge. Uniqueness of the full real row gives the head
bound before any projection is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Anchor

open Set Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Window (head)
open Cap.Survey (value)
open Twist.Subchart (Frame Reads single)
open Blend (Affine Prepared)
open scoped InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {E T O : Set ℂ} {κ a A C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x z w Ω : H} {B : VonNeumannAlgebra H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {K : Submodule ℂ H} {U : Motion H}

local notation "V" => Survey.value M Ω κ a E T D
local notation "F" => (fun x => head (M ∅) (M E) (M O) M x Ω)

theorem weighted {G : H → ℝ} (h : Blend.Affine B Ω G) (hx : Blend.Prepared B Ω x) : Echo.weight G x = G x := by
  by_cases he : x = 0
  · simp [he,Echo.weight,h.zero]
  have hp := norm_pos_iff.mpr he
  rw [Echo.weight,Read.Mix.direction,← Complex.ofReal_inv,h.scale hx ‖x‖⁻¹ (inv_pos.mpr hp),
    inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ hp.ne')]

variable [TopologicalSpace.SeparableSpace H]

theorem front (m : Mesh.Input M Ω) (k : Band.Budget (M O) Ω (M O).commutant (M E) C)
    (g : Band.Gap E O) (he : E.Nonempty) (hc : 0 ≤ C) (hl : M O ≤ B)
    (h : Subchart.Reads u v M κ a E T D (M ∅) (M E) (M O) w)
    (hz : Price.Actual u v (Echo.weight V) z) :
    ‖w-z‖ ≤ Band.cost C := by
  obtain ⟨g₀,_⟩ := Band.empty m g he hc k
  obtain ⟨l,hp⟩ := g₀.ladder m g
  have hv := UniqueCFT.Entropy.PulseWord.Algebra.vacuum m.unit
  have ha := Head.affine hv l hp hl (show M ∅ ≤ M ∅ from le_rfl)
    (m.net.planar.locality (by simp)) l.core
  have ht : Price.Actual u v F (w-z) := by
    refine (h.actual.sub hz).replace fun y hy => ?_
    simp only [Echo.weight,single,mul_add,add_sub_cancel_right]
    exact weighted ha hy
  obtain ⟨y,hy,hr⟩ := k.vector m g he hc hl u v
  rwa [ht.unique hr]

theorem edge (d : Frame M Ω κ a D E T B) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hf : U Ω = Ω) (hl : conjugate U B = B) (hm : ∀ E, conjugate U (M E) = M E) :
    ∃ z, Price.Actual u v (Echo.weight V) z ∧ Lever.Represents u v V z := by
  obtain ⟨C,hC,h⟩ := d.fixed u v hf hl hm
  obtain ⟨z,_,hz⟩ := h.represents hC d.bounded.vacuum.unit
  have he := Price.represent hz
  exact ⟨z,he,he.in_range,fun x w hp hx =>
    (congrArg Complex.re (hz.reads x w hp hx Submodule.mem_top)).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Anchor
end
