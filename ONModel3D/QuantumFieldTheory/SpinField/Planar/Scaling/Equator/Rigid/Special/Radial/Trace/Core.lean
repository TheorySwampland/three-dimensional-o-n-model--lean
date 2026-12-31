module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Dense
public import UniqueCFT.Conformal.Modular.Limit.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Mollify
import Mathlib.Tactic.Linarith

/-! A smooth operator that commutes with a smeared field preserves
its domain. Such operators and their adjoints generate an algebra.
Weak commutation extends to the generated von Neumann algebra by
applying the two-vector approximation to a vector and its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

open UniqueCFT.Modular
variable [CompleteSpace H] {U : ℝ → Motion H} {F : orbit U →ₗ[ℂ] H}
    {X Y : H →L[ℂ] H} {N : VonNeumannAlgebra H}

def Preserves (F : orbit U →ₗ[ℂ] H) (X : H →L[ℂ] H) : Prop :=
  ∀ v : orbit U, ∃ w : orbit U, w.val = X v ∧ F w = X (F v)

omit [CompleteSpace H] in
theorem Preserves.add (hX : Preserves F X) (hY : Preserves F Y) : Preserves F (X+Y) := by
  intro v
  obtain ⟨w,hw,hw'⟩ := hX v
  obtain ⟨z,hz,hz'⟩ := hY v
  exact ⟨w+z,congrArg₂ (· + ·) hw hz,(map_add F w z).trans (congrArg₂ (· + ·) hw' hz')⟩

omit [CompleteSpace H] in
theorem Preserves.mul (hX : Preserves F X) (hY : Preserves F Y) : Preserves F (X*Y) := by
  intro v
  obtain ⟨w,hw,hw'⟩ := hY v
  obtain ⟨z,hz,hz'⟩ := hX w
  exact ⟨z,hz.trans (congrArg X hw),hz'.trans (congrArg X hw')⟩

omit [CompleteSpace H] in
theorem Preserves.scalar (F : orbit U →ₗ[ℂ] H) (c : ℂ) :
    Preserves F (algebraMap ℂ (H →L[ℂ] H) c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact fun v => ⟨c • v,rfl,map_smul F c v⟩

def algebra (F : orbit U →ₗ[ℂ] H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {X | Preserves F X ∧ Preserves F (star X)}
  add_mem' := fun {X Y} hX hY => ⟨hX.1.add hY.1,by rw [star_add]; exact hX.2.add hY.2⟩
  mul_mem' := fun {X Y} hX hY => ⟨hX.1.mul hY.1,by rw [star_mul]; exact hY.2.mul hX.2⟩
  algebraMap_mem' c := ⟨Preserves.scalar F c,by
    rw [← algebraMap_star_comm]
    exact Preserves.scalar F _⟩
  star_mem' := fun {X} hX => ⟨hX.2,by rw [star_star]; exact hX.1⟩

def generated (F : orbit U →ₗ[ℂ] H) := (coreCommutant (algebra F)).commutant

theorem weak (hsym : ∀ z v : orbit U, ⟪z.val,F v⟫_ℂ = ⟪F z,v.val⟫_ℂ)
    (hX : X ∈ generated F) (z v : orbit U) : ⟪F z,X v⟫_ℂ = ⟪z.val,X (F v)⟫_ℂ := by
  have hc : CoreFor (algebra F) (generated F) := by
    intro T ht
    rw [generated,VonNeumannAlgebra.commutant_commutant]
    exact mem_coreCommutant.mpr ht
  have h₁ : Continuous (fun a : Block.Pair H => ⟪F z,a.fst⟫_ℂ) :=
    continuous_const.inner (WithLp.continuous_fst 2 H H)
  have h₂ : Continuous (fun a : Block.Pair H => ⟪z.val,a.snd⟫_ℂ) :=
    continuous_const.inner (WithLp.continuous_snd 2 H H)
  refine closure_minimal ?_ (isClosed_eq h₁ h₂) (Block.two_vectors hc hX v (F v))
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨w,hw,hw'⟩ := hB.1 v
  change ⟪F z,B v⟫_ℂ = ⟪z.val,B (F v)⟫_ℂ
  rw [← hw,← hw',hsym]

theorem generated_of_smooth (hU : Group U) (hs : Strong U)
    (hN : ∀ᶠ t in 𝓝 (0:ℝ), moved U X t ∈ N) (hg : smooth U N ≤ algebra F) :
    X ∈ generated F := by
  classical
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hN
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T hT
  ext v
  apply dist_eq_zero.mp
  refine le_antisymm ?_ dist_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let d := ε / (‖T‖+1)
  obtain ⟨f,hf,hc,hsupp,he⟩ := smear_close hU hs X (by unfold d; positivity : 0 < d)
    (half_pos hδ) {v,T v}
  let Z := smear hU hs X f hf.continuous hc
  have hz : Z ∈ smooth U N := by
    refine smear_smooth hU hs hf hc ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hδ)] with s hs' t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs'
    have h₁ := hsupp _ ht
    refine hd ?_
    rw [Real.dist_eq,sub_zero]
    have := abs_add_le (t-s) s
    rw [sub_add_cancel] at this
    linarith
  have heq : Z (T v) = T (Z v) := DFunLike.congr_fun (mem_coreCommutant.mp hT _ (hg hz)) v
  change dist (T (X v)) (X (T v)) ≤ _
  have hv : ‖Z v - X v‖ ≤ d := he _ (by simp)
  have hw : ‖Z (T v) - X (T v)‖ ≤ d := he _ (by simp)
  refine (dist_triangle _ (T (Z v)) _).trans ?_
  rw [dist_comm (T (X v)),dist_eq_norm,← map_sub,← heq,dist_eq_norm,zero_add]
  refine (add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) hw).trans_eq ?_
  rw [← add_one_mul,show d = ε / (‖T‖+1) from rfl,mul_div_cancel₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
