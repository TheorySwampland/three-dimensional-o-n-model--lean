module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Push

/-! A finite family may be prepared in distinct coordinates. Once each preparation is carried to a common enclosing disk, every exterior response relation becomes an exact coefficient identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self opposite)
open Cap.Local (response)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Filter Set
open scoped Topology Real InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D M : VonNeumannAlgebra H} {Ω x y z : H} {V : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {F G : H → ℝ}

open UniqueCFT.Geometry.Wedge (conjugate_commutant conjugate_mul conjugate_mono)
open Twist.Price (Actual)
variable {U : Motion H}

theorem moved_response (hv : V Ω = Ω) (hi : conjugate V D ≤ B)
    (Y : self B.commutant) (F : H → ℝ) :
    response (F ∘ V.symm) Ω (Y.val Ω) =
      response F Ω ((back (conjugate_commutant V D).symm (widen (anti hi) Y)).val Ω) := by
  let Y' := back (conjugate_commutant V D).symm (widen (anti hi) Y)
  have hy : Y'.val Ω = V.symm (Y.val Ω) := by
    change V.symm (Y.val (V Ω)) = _
    rw [hv]
  rw [hy]
  simp only [response,Function.comp_apply,map_add,map_sub,V.symm_apply_eq.mpr hv.symm]

theorem align (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    {W : Motion H} (hu : U Ω = Ω) (hi : conjugate U M ≤ B)
    (he : U*W = V) {i : Cyclic M Ω} {j : Cyclic M.commutant Ω}
    (h : Actual i j (F ∘ W.symm) x) :
    Actual u v (F ∘ V.symm) (push i j u v hu hi x) := by
  subst V
  exact push_actual u v hu hi h

variable {β : Type} [Fintype β]

theorem common (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V D ≤ B) (c : β → ℝ) (f : β → H → ℝ)
    (hz : ∀ Y : self D.commutant, ∑ k, c k * response (f k) Ω (Y.val Ω) = 0)
    (w : β → H) (hw : ∀ k, Actual u v (f k ∘ V.symm) (w k))
    (a : H) : ∑ k, (c k:ℂ) * ⟪a,w k⟫_ℂ = 0 := by
  refine evaluate c hw (fun Y => ?_) a
  simp only [moved_response hv hi Y]
  exact hz _

theorem table (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (i : Cyclic M Ω) (j : Cyclic M.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V D ≤ B) (c : β → ℝ) (f : β → H → ℝ)
    (hz : ∀ Y : self D.commutant, ∑ k, c k * response (f k) Ω (Y.val Ω) = 0)
    (R W : β → Motion H) (hf : ∀ k, R k Ω = Ω) (hm : ∀ k, conjugate (R k) M ≤ B)
    (he : ∀ k, R k * W k = V) (w : β → H) (hw : ∀ k, Actual i j (f k ∘ (W k).symm) (w k))
    (a : H) : ∑ k, (c k:ℂ) * ⟪a,push i j u v (hf k) (hm k) (w k)⟫_ℂ = 0 :=
  common u v hv hi c f hz _ (fun k => align u v (hf k) (hm k) (he k) (hw k)) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry
end
