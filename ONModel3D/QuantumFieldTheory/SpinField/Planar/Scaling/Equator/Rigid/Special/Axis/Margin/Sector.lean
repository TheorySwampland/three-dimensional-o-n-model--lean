module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SectorDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Local
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Construct each local standard subspace in the same one-leg Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Complex ClosedSubmodule
open Projection
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {D : Set (Point 2)} {a : Point 2} {M : VonNeumannAlgebra E}

private theorem cyclic_of_dense_span (K : ClosedSubmodule ℝ H) {A : Set H}
    (hA : A ⊆ K) (hd : Dense (Submodule.span ℂ A : Set H)) : K ⊔ K.mulI = ⊤ := by
  let T := K ⊔ K.mulI
  have hi : T.mulI = T := by
    rw [show T = K ⊔ K.mulI from rfl, mulI_sup, mulI_mulI_eq, sup_comm]
  have hs (c : ℂ) {x : H} (hx : x ∈ T) : c • x ∈ T := by
    have him : I • x ∈ T := hi ▸ mulI_mem hx
    rw [← re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    exact T.add_mem (T.smul_mem _ hx) (T.smul_mem _ him)
  have hspan : (Submodule.span ℂ A : Set H) ⊆ T := by
    intro x hx
    change x ∈ Submodule.span ℂ A at hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact (show K ≤ T from le_sup_left) (hA hz)
    | zero => exact T.zero_mem
    | add _ _ _ _ hy hz => exact T.add_mem hy hz
    | smul c _ _ hz => exact hs c hz
  exact top_unique fun x _ => closure_minimal hspan T.isClosed (hd x)

variable [CompleteSpace H]

theorem sector_of_dense_windows (V : H →ₗᵢ[ℂ] E) (b : RealTest → H)
    (hleg : ∀ f : RealTest, HasCompactSupport ⇑f → V (b f) = leg J 0 f)
    (hd : Dense (Submodule.span ℂ (windows b D) : Set H))
    (hp : Pulses J M D) (hM' : Cyclic M.commutant J.vacuum.val) :
    ∃ S : Sector J D H, S.embed = V ∧ S.vector = b := by
  let B : RealTest →ₗ[ℝ] H :=
    (V.toContinuousLinearMap.adjoint.restrictScalars ℝ).toLinearMap.comp (legLinear J)
  have hb (f : RealTest) (hf : HasCompactSupport ⇑f) : B f = b f := by
    change V.toContinuousLinearMap.adjoint (leg J 0 f) = b f
    rw [← hleg f hf]
    exact DFunLike.congr_fun V.adjoint_comp_self (b f)
  let K : ClosedSubmodule ℝ H := ⟨((localTests D).map B).topologicalClosure, isClosed_closure⟩
  have hfull : closure (windows b D) = (K : Set H) := by
    change closure (windows b D) = closure ((localTests D).map B : Set H)
    apply congrArg closure
    ext x
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f,hf,hb f hf.1⟩
    · rintro ⟨f,hf,rfl⟩
      have hfi : Inside D f := hf
      exact ⟨f,hfi,(hb f hfi.1).symm⟩
  have ha (f : RealTest) (hf : Inside D f) : V (b f) = leg J 0 f :=
    hleg f hf.1
  have hmap (x : H) (hx : x ∈ K) : V x ∈ localSpace M J.vacuum.val := by
    refine closure_minimal ?_ ((localSpace M J.vacuum.val).isClosed.preimage V.continuous)
      (show x ∈ closure (windows b D) from hfull.symm ▸ hx)
    rintro _ ⟨f,hf,rfl⟩
    change V (b f) ∈ localSpace M J.vacuum.val
    rw [ha f hf]
    exact hp.leg_mem 0 hf
  have hsep : K ⊓ K.mulI = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨y, hy, he⟩ := mem_mulI_iff.mp hx.2
    have hi : V x ∈ (localSpace M J.vacuum.val) ⊓ (localSpace M J.vacuum.val).mulI := by
      refine ⟨hmap _ hx.1, ?_⟩
      rw [he, map_smul]
      exact mulI_mem (hmap _ hy)
    rw [space_separating hM', mem_bot] at hi
    exact mem_bot.mpr (V.injective (hi.trans (map_zero V).symm))
  have hcyc : K ⊔ K.mulI = ⊤ :=
    cyclic_of_dense_span K (hfull ▸ subset_closure) hd
  exact ⟨⟨⟨K, hsep, hcyc⟩, b, V, ha, hfull⟩, rfl, rfl⟩

theorem fixed_sector (V : H →ₗᵢ[ℂ] E) (b : RealTest → H)
    (hleg : ∀ f : RealTest, HasCompactSupport ⇑f → V (b f) = leg J 0 f)
    (hdense : Dense (Submodule.span ℂ (windows b Set.univ) : Set H))
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W) (hD : D ∈ 𝓝 a)
    (hp : Pulses J M D) (hM' : Cyclic M.commutant J.vacuum.val) :
    ∃ S : Sector J D H, S.embed = V ∧ S.vector = b :=
  sector_of_dense_windows V b hleg (sector_windows_dense V b hleg hdense hr had hw hW hD) hp hM'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
