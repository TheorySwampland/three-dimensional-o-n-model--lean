module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Arm

/-! Contract a covariant pair of polynomials against the same orthogonal band action. The moving inverse acts on the second column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel

open Finset Network Network.Flow
open Mark (Space word fill)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Experiment.Price (action_plain plain_turn)
open Turn.Column (readNodes read_word)
open Mark.Group (action)
open scoped Classical

variable {κ : Type} {F : Frame κ}

open Network.Eliminate (low bandTurn)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Mark.Group.Band (Covariant)
open Experiment.Price (rotate)
open Coordinate (chart)
open Critical
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {x y : κ → Space ℝ} {D : Slot.Block κ}

theorem orthogonal (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (g : Group3) (j k : κ) :
    (∑ i, ⟪e j,bandTurn sp.system sp.orthogonal g (e i)⟫ *
      ⟪e k,bandTurn sp.system sp.orthogonal g (e i)⟫) = if j = k then 1 else 0 := by
  let T (g : Group3) := bandTurn sp.system sp.orthogonal (p := P) g
  have ht (z : low Q Δ P) : T g (T g⁻¹ z) = z := by
    unfold T
    rw [← Eliminate.bandTurn_mul,mul_inv_cancel]
    apply Subtype.ext
    rw [Eliminate.bandTurn_apply,map_one]
    rfl
  have hu (σ : Group3) (z w : low Q Δ P) : ⟪T σ z,T σ w⟫ = ⟪z,w⟫ :=
    (Letter.Packet.Field.Annulus.Symmetry.action sp.system sp.orthogonal σ).inner_map_map z.val w.val
  have hv (i h : κ) : ⟪e h,T g (e i)⟫ = ⟪T g⁻¹ (e h),e i⟫ := by
    rw [← hu g (T g⁻¹ (e h)) (e i),ht]
  calc
    _ = ∑ i, ⟪T g⁻¹ (e j),e i⟫ * ⟪e i,T g⁻¹ (e k)⟫ :=
      sum_congr rfl fun i _ => congrArg₂ (· * ·) (hv i j)
        ((hv i k).trans (real_inner_comm _ _))
    _ = _ := by rw [e.sum_inner_mul_inner,hu,orthonormal_iff_ite.mp e.orthonormal]

theorem rotates (hx : Covariant sp e x) (g : Group3) (b : κ → ℝ) :
    action ℝ g (fill x b) = fill x (rotate sp e g b) := by
  obtain ⟨v,rfl⟩ := (chart e).surjective b
  rw [Experiment.Price.rotate_apply,ContinuousLinearEquiv.symm_apply_apply]
  simpa only [Mark.fill_apply,Coordinate.component,Algebra.algebraMap_self,
    RingHom.id_apply] using hx.expand g v

def applied (x : κ → Space ℝ) (D : Slot.Block κ) (i : κ) :=
  fill x (D (Pi.single i 1))

theorem covariant (hx : Covariant sp e x) (hD : ∀ g, Commute (rotate sp e g) D) :
    Covariant sp e (applied x D) := by
  intro g i
  have h : rotate sp e g (D (Pi.single i 1)) = D (rotate sp e g (Pi.single i 1)) :=
    congrArg (fun A : Slot.Block κ => A (Pi.single i 1)) (hD g).eq
  rw [applied,rotates hx,h,Experiment.Price.rotate_apply,Coordinate.single]
  let f := (fill (J := ℝ) x).comp D.toLinearMap
  simpa only [f,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Coordinate.component,
    Algebra.algebraMap_self,RingHom.id_apply,applied] using
      Mark.apply_vector f (chart e (bandTurn sp.system sp.orthogonal g (e i)))

theorem contract (hx : Covariant sp e x) (hy : Covariant sp e y)
    (g : Group3) (B : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ) :
    (∑ i, B (action ℝ g (x i)) (action ℝ g (y i))) = ∑ i, B (x i) (y i) := by
  simp only [hx g,hy g,Algebra.algebraMap_self,RingHom.id_apply,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,orthogonal sp e g,ite_mul,one_mul,zero_mul]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel
end
