module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Regular

/-! The centered invariant tests form a retract of the regular
tests. The compressed dynamics and every positive iterate are the
restrictions of the original block prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight

def Sym : Submodule ℝ (regular hk) where
  carrier := {h | average hk h = 0 ∧ ∀ g, U.onTest hk g h = h}
  zero_mem' := ⟨map_zero _,fun _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by rw [map_add,hx,hy,add_zero],fun g => by rw [map_add,hx',hy']⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨by rw [map_smul,hx,smul_zero],fun g => by rw [map_smul,hx']⟩

def I : U.Sym hk →ₗ[ℝ] regular hk := (U.Sym hk).subtype

theorem injective : Function.Injective (U.I hk) := Subtype.val_injective

theorem centered (x : U.Sym hk) : average hk (U.I hk x) = 0 := x.property.1

theorem invariant (g : Γ) (x : U.Sym hk) : U.onTest hk g (U.I hk x) = U.I hk x :=
  x.property.2 g

variable [Fintype Γ]

def reynolds : Module.End ℝ (regular hk) :=
  (Fintype.card Γ:ℝ)⁻¹ • ∑ g, U.onTest hk g

theorem reynolds_apply (x : regular hk) :
    U.reynolds hk x = (Fintype.card Γ:ℝ)⁻¹ • ∑ g, U.onTest hk g x := by
  rw [reynolds,LinearMap.smul_apply,LinearMap.sum_apply]

theorem reynolds_invariant (g : Γ) (x : regular hk) :
    U.onTest hk g (U.reynolds hk x) = U.reynolds hk x := by
  rw [U.reynolds_apply,map_smul,map_sum]
  simp_rw [← U.onTest_mul]
  exact congrArg ((Fintype.card Γ:ℝ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft g) (fun h => U.onTest hk h x))

theorem invariant_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    (Fintype.card Γ:ℝ)⁻¹ • (∑ _g : Γ, x) = x := by
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀
    (by positivity : (Fintype.card Γ:ℝ) ≠ 0),one_smul]

theorem reynolds_fixed (x : regular hk) (hx : ∀ g, U.onTest hk g x = x) :
    U.reynolds hk x = x := by
  rw [U.reynolds_apply]
  simp_rw [hx]
  exact invariant_sum x

theorem reynolds_mean (x : regular hk) : average hk (U.reynolds hk x) = average hk x := by
  rw [U.reynolds_apply,map_smul,map_sum]
  simp_rw [U.onTest_mean]
  exact invariant_sum _

variable {hk} (e : Estimates hk)

def C : regular hk →ₗ[ℝ] U.Sym hk :=
  (U.reynolds hk - (average hk).smulRight (unitTest e)).codRestrict (U.Sym hk) (by
    intro x
    change U.reynolds hk x - average hk x • unitTest e ∈ U.Sym hk
    refine ⟨?_,fun g => ?_⟩
    · rw [map_sub,U.reynolds_mean,map_smul,average_unit,smul_eq_mul,mul_one,sub_self]
    rw [map_sub,U.reynolds_invariant,map_smul,U.onTest_unit])

theorem project (x : regular hk) :
    U.I hk (U.C e x) = U.reynolds hk x - average hk x • unitTest e := rfl

theorem project_of_mem (x : regular hk) (hx : x ∈ U.Sym hk) : U.I hk (U.C e x) = x := by
  rw [U.project,U.reynolds_fixed hk x hx.2,hx.1,zero_smul,sub_zero]

theorem retract : (U.C e).comp (U.I hk) = LinearMap.id := by
  refine LinearMap.ext fun x => U.injective hk ?_
  exact U.project_of_mem e _ x.property

theorem C_unit : U.C e (unitTest e) = 0 := by
  apply U.injective hk
  rw [U.project,U.reynolds_fixed hk _ (U.onTest_unit e),average_unit,one_smul,sub_self,map_zero]

omit [Fintype Γ] in
theorem advance_mem (hh : Homogeneous q) (x : U.Sym hk) :
    advance hh e (U.I hk x) ∈ U.Sym hk := by
  refine ⟨advance_centered hh e (U.centered hk x),fun g => ?_⟩
  rw [U.onTest_advance,U.invariant]

def reduced (hh : Homogeneous q) (e : Estimates hk) : Module.End ℝ (U.Sym hk) :=
  (U.C e).comp ((advance hh e).comp (U.I hk))

theorem reduced_apply (hh : Homogeneous q) (x : U.Sym hk) :
    U.I hk (U.reduced hh e x) = advance hh e (U.I hk x) :=
  U.project_of_mem e _ (U.advance_mem e hh x)

theorem reduced_power (hh : Homogeneous q) (n : ℕ) (x : U.Sym hk) :
    U.I hk ((U.reduced hh e ^ n) x) = (advance hh e ^ n) (U.I hk x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,U.reduced_apply,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end
