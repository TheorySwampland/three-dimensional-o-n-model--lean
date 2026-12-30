module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Vacuum

/-! Words of a magnetic field inside a larger space. A symmetry of an
algebra of the larger space may be known on single insertions only. If the
commutant of the algebra compresses into the commutant of the local fields,
the symmetry moves every local word letter by letter. No duality of the
magnetic algebras is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection (Inside Pulses leg field)
open Rigid.Special.Axis.MagneticNet (compress compress_inner)
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {K : VonNeumannAlgebra E} {M : VonNeumannAlgebra H}
    {J : E →ₗᵢ[ℂ] H} {D : Set (Point 2)}

/-- A list of real smeared fields. -/
abbrev Reading := List (Fin 2 × RealTest)

/-- The letters of a real list. -/
def letters (w : Reading) : List (JointField.Letter 2 (Fin 2)) :=
  w.map fun a => (a.1,JointField.complexify a.2)

/-- The vacuum vector of a real list. -/
def value (A : JointField 2 E (Fin 2)) (w : Reading) : E := A.vector (letters w)

/-- The larger algebra sees the local fields through its commutant. -/
def Sees (J : E →ₗᵢ[ℂ] H) (M : VonNeumannAlgebra H) (K : VonNeumannAlgebra E) : Prop :=
  ∀ C ∈ M.commutant, compress J C ∈ K.commutant

/-- An operator of the commutant passes the first field of a list. -/
theorem Sees.pass (h : Sees J M K) (hp : Pulses A K D) {C : H →L[ℂ] H} (hC : C ∈ M.commutant)
    {a : Fin 2 × RealTest} (ha : Inside D a.2) (w : Reading) :
    ⟪C (J A.vacuum.val),J (value A (a :: w))⟫_ℂ = ⟪C (J (leg A a.1 a.2)),J (value A w)⟫_ℂ := by
  have hm := hp.weak a.1 ha (compress J C) (h C hC) A.vacuum (A.word (letters w) A.vacuum)
  rw [compress_inner,compress_inner] at hm
  exact hm

/-- A symmetry of the larger algebra that moves the single fields moves the words. -/
theorem Sees.word (h : Sees J M K) (hp : Pulses A K D)
    (hc : Cyclic M.commutant (J A.vacuum.val)) {V : Motion H}
    (hv : V (J A.vacuum.val) = J A.vacuum.val) (hV : conjugate V M = M) {v w : Reading}
    (hw : List.Forall₂ (fun a b => a.1 = b.1 ∧ Inside D a.2 ∧ Inside D b.2 ∧
      V (J (leg A a.1 a.2)) = J (leg A b.1 b.2)) v w) :
    V (J (value A v)) = J (value A w) := by
  induction hw with
  | nil => exact hv
  | @cons a b v w hab _ ih =>
    obtain ⟨-,ha,hb,hl⟩ := hab
    apply ext_inner_left ℂ
    suffices he : (fun y => ⟪y,V (J (value A (a :: v)))⟫_ℂ) = fun y => ⟪y,J (value A (b :: w))⟫_ℂ from
      congrFun he
    apply DenseRange.equalizer hc (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext C
    let B := V.conjStarAlgEquiv.symm C.val
    have hB : B ∈ M.commutant := by
      refine mem_conjugate.mp ?_
      rw [← conjugate_commutant,hV]
      exact C.property
    have hx (x : H) : V (B x) = C.val (V x) := by
      change V (V.symm (C.val (V x))) = _
      rw [V.apply_symm_apply]
    change ⟪C.val (J A.vacuum.val),V (J (value A (a :: v)))⟫_ℂ =
      ⟪C.val (J A.vacuum.val),J (value A (b :: w))⟫_ℂ
    rw [h.pass hp C.property hb,← hl,← ih,← hx,V.inner_map_map,← h.pass hp hB ha,
      ← V.inner_map_map (B (J A.vacuum.val)),hx,hv]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
