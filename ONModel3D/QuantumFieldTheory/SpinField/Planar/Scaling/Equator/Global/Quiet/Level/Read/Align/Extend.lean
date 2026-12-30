module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Distance
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Extend the difference of two local states to a form on two
copies of the algebra. The specified scalar value saturates the
norm bound of the extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align

open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open Function

variable {ε : ℝ}

private theorem extend {E A : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] (i : E →ₗ[ℂ] A) (hi : Injective i)
    (f : E →ₗ[ℂ] ℂ) (hε : 0 ≤ ε) (hf : ∀ x, ‖f x‖ ≤ ε * ‖i x‖) :
    ∃ g : A →L[ℂ] ℂ, ‖g‖ ≤ ε ∧ ∀ x, g (i x) = f x := by
  let e := LinearEquiv.ofInjective i hi
  let u := f.comp e.symm.toLinearMap
  have hu (y : LinearMap.range i) : ‖u y‖ ≤ ε * ‖y‖ := by
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact hf x
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq i.range (u.mkContinuous ε hu)
  refine ⟨g,hn.trans_le (u.mkContinuous_norm_le hε hu),fun x => ?_⟩
  have h := hg (e x)
  rw [LinearMap.mkContinuous_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at h
  exact h

variable {A : Type*} [CStarAlgebra A]

private def shifted (A : Type*) [CStarAlgebra A] : A × ℂ →ₗ[ℂ] A × A where
  toFun z := (z.2 • (1:A) + z.1, z.2 • (1:A) - z.1)
  map_add' z w := by
    apply Prod.ext
    · change (z.2+w.2) • (1:A) + (z.1+w.1) = (z.2 • (1:A)+z.1)+(w.2 • (1:A)+w.1)
      rw [add_smul]
      abel
    change (z.2+w.2) • (1:A) - (z.1+w.1) = (z.2 • (1:A)-z.1)+(w.2 • (1:A)-w.1)
    rw [add_smul]
    abel
  map_smul' c z := by
    apply Prod.ext
    · change (c*z.2) • (1:A) + c • z.1 = c • (z.2 • (1:A)+z.1)
      rw [mul_smul,smul_add]
    change (c*z.2) • (1:A) - c • z.1 = c • (z.2 • (1:A)-z.1)
    rw [mul_smul,smul_sub]

private theorem shifted_injective [Nontrivial A] : Injective (shifted A) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ h
  change (c • (1:A) + a,c • (1:A) - a) = (d • (1:A) + b,d • (1:A) - b) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have he : c • (1:A) = d • (1:A) := by
    apply smul_right_injective A (two_ne_zero (α := ℂ))
    change (2:ℂ) • (c • (1:A)) = (2:ℂ) • (d • (1:A))
    rw [two_smul,two_smul]
    calc
      _ = (c • (1:A) + a) + (c • (1:A) - a) := by abel
      _ = (d • (1:A) + b) + (d • (1:A) - b) := by rw [h₁,h₂]
      _ = _ := by abel
  rw [he] at h₁
  exact Prod.ext (add_left_cancel h₁) (smul_left_injective ℂ one_ne_zero he)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x y : H}

theorem closed (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [VonNeumannAlgebra.coe_toStarSubalgebra,← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

attribute [local instance] closed

local notation "N" => M.toStarSubalgebra

theorem extension [Nontrivial H] (hx : ‖x‖ = 1) (hε : 0 ≤ ε) (h : Close M x y ε) :
    ∃ g : N × N →L[ℂ] ℂ, ‖g‖ ≤ ε ∧ g 1 = ε ∧
      ∀ a : N, g (a,-a) = expect x a.val - expect y a.val := by
  let f : N × ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun z => (ε:ℂ)*z.2 + (expect x z.1.val - expect y z.1.val)
      map_add' := by
        rintro ⟨a,c⟩ ⟨b,d⟩
        change (ε:ℂ)*(c+d) + (expect x (a.val+b.val) - expect y (a.val+b.val)) = _
        rw [map_add,map_add]
        dsimp
        ring
      map_smul' := by
        rintro z ⟨a,c⟩
        change (ε:ℂ)*(z*c) + (expect x (z • a.val) - expect y (z • a.val)) = _
        rw [map_smul,map_smul]
        simp only [RingHom.id_apply,smul_eq_mul]
        ring }
  have hb (z : N × ℂ) : ‖f z‖ ≤ ε * ‖shifted N z‖ :=
    pair_norm hx hε h z.1.property z.2
  obtain ⟨g,hg,he⟩ := extend (shifted N) shifted_injective f hε hb
  refine ⟨g,hg,?_,fun a => ?_⟩
  · change g (1,1) = ε
    simpa [shifted,f] using he (0,1)
  simpa [shifted,f] using he (a,0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align
end
