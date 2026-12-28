module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Reduction
public import UniqueCFT.Analysis.Rigidity.Arc.ArcOrder
public import UniqueCFT.Analysis.Rigidity.Arc.Local
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! A uniformizer and a coefficient field give a local embedding of a
discrete valuation ring into the one-parameter power series ring. The
construction assembles the compatible finite jets of the uniformizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe

open IsLocalRing PowerSeries UniqueCFT.Rigidity.Arc Selection.Valuation

variable {K : Type} [Field K]

theorem truncate_reduction {m n : ℕ} (h : m ≤ n) (p : PowerSeries K) :
    Jet.truncate h (reduction n p) = reduction m p := by
  rw [reduction_apply,reduction_apply,Jet.truncate_mk,Jet.mk_eq_iff,Polynomial.X_pow_dvd_iff]
  intro j hj
  rw [Polynomial.coeff_sub,coeff_trunc,coeff_trunc,
    ite_eq_left (hj.trans_le (Nat.succ_le_succ h)),ite_eq_left hj,sub_self]

theorem reduction_ext {p q : PowerSeries K} (he : ∀ n, reduction n p = reduction n q) :
    p = q := by
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  exact (reduction_zero n _).mp (by rw [map_sub,he n,sub_self]) n le_rfl

theorem glue (z : ∀ n, Jet K n) (hz : ∀ {m n} (h : m ≤ n), Jet.truncate h (z n) = z m) :
    ∃ p : PowerSeries K, ∀ n, reduction n p = z n := by
  choose q hq using fun n => reduction_surjective n (z n)
  refine ⟨PowerSeries.mk fun n => coeff n (q n),fun n => ?_⟩
  rw [← hq n,← sub_eq_zero,← map_sub,reduction_zero]
  intro j hj
  rw [map_sub,coeff_mk,← map_sub]
  apply (reduction_zero j _).mp _ j le_rfl
  rw [map_sub,hq,← truncate_reduction hj,hq,hz hj,sub_self]

variable {B : Type} [CommRing B] [Algebra K B] [IsDomain B] [IsDiscreteValuationRing B]

theorem parameter (hr : ∀ x : B, ∃ c : K, x - algebraMap K B c ∈ maximalIdeal B) :
    ∃ φ : B →ₐ[K] PowerSeries K, IsLocalHom φ ∧ Function.Injective φ := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  let z (n : ℕ) := Uniformizer.toJet hr hπ n
  choose f hf using fun x : B => glue (fun n => z n x)
    (fun h => Uniformizer.toJet_truncate hr hπ h x)
  let φ : B →ₐ[K] PowerSeries K :=
    { toFun := f
      map_zero' := reduction_ext fun n => by rw [hf,map_zero,map_zero]
      map_one' := reduction_ext fun n => by rw [hf,map_one,map_one]
      map_add' := fun x y => reduction_ext fun n => by rw [hf,map_add,map_add,hf,hf]
      map_mul' := fun x y => reduction_ext fun n => by rw [hf,map_mul,map_mul,hf,hf]
      commutes' := fun c => reduction_ext fun n => by
        rw [hf,AlgHom.commutes,← C_eq_algebraMap,reduction_apply,trunc_C,Jet.mk_C] }
  refine ⟨φ,⟨fun x hx => ?_⟩,?_⟩
  · have : IsLocalHom (z 0) := Uniformizer.local_toJet hr hπ 0
    apply isUnit_of_map_unit (z 0) x
    rw [← hf]
    exact hx.map (reduction 0)
  apply (injective_iff_map_eq_zero φ).mpr
  intro x hx
  have hz (n : ℕ) : x ∈ maximalIdeal B ^ (n+1) := by
    rw [← Uniformizer.toJet_mem hr hπ]
    change z n x = 0
    rw [← hf,show f x = 0 from hx,map_zero]
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal B)
    Ideal.IsPrime.ne_top',Ideal.mem_iInf]
  exact fun n => Ideal.pow_le_pow_right (Nat.le_succ n) (hz n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe
end
