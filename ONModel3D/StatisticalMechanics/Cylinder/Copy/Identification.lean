module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Basic
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Block
import Mathlib.Tactic

/-! Identification of the defining copy equation with intertwining
for the inverse pullback action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Representation
open Vacuum (turn)

variable {N d L : ℕ+} {β b E : ℝ} {p : Option Momentum} {R : Action N d}

theorem copy_iff {F : Carrier d →ₗ[ℂ] Wave N L} :
    IsCopy β b R p E F ↔
    (∀ (g : GroupO N) x s, F (R g x) s = F x (turn L g⁻¹ s)) ∧
      ∀ x, IsEigenfunction β (b * Real.exp (-E)) (F x) ∧ HasMomentum p (F x) := by
  refine and_congr_left' ⟨?_,?_⟩
  · intro h g x s
    have he := h g _ _ (Vacuum.rotates g (turn L g⁻¹ s)) x
    rwa [← Spectral.turn_mul,mul_inv_cancel,Spectral.turn_one] at he
  intro h g s t ht x
  rw [h,← Vacuum.turn_eq ht,← Spectral.turn_mul,inv_mul_cancel,Spectral.turn_one]

variable {V : Type} [AddCommGroup V] [Module ℂ V] (R)
    (U : Representation ℂ (GroupO N) V) (ι : V →ₗ[ℂ] Wave N L)
    (hu : ∀ g v s, ι (U g v) s = ι v (turn L g⁻¹ s))
    (hr : ∀ f, f ∈ LinearMap.range ι ↔
      IsEigenfunction β (b * Real.exp (-E)) f ∧ HasMomentum p f)

def includeMap : IntertwiningMap R U →ₗ[ℂ] copies β b L R p {E} where
  toFun F := ⟨ι.comp F.toLinearMap,by
    rw [mem_singleton,copy_iff]
    refine ⟨?_,fun x => (hr _).mp ⟨F x,rfl⟩⟩
    intro g x s
    change ι (F (R g x)) s = ι (F x) _
    rw [IntertwiningMap.isIntertwining R U F,hu]⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ => map_add ι _ _
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ => map_smul ι _ _

theorem includeMap_bijective (hi : Function.Injective ι) :
    Function.Bijective (includeMap R U ι hu hr) := by
  constructor
  · intro F G h
    apply IntertwiningMap.ext
    refine LinearMap.ext fun x => hi ?_
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  intro F
  have hc := copy_iff.mp (mem_singleton.mp F.property)
  let ψ := F.val.codRestrict (LinearMap.range ι) (fun x => (hr _).mpr (hc.2 x))
  let φ := (LinearEquiv.ofInjective ι hi).symm.toLinearMap.comp ψ
  have he (x : Carrier d) : ι (φ x) = F.val x :=
    LinearEquiv.ofInjective_symm_apply ι (h := hi) (ψ x)
  refine ⟨⟨φ,fun g => LinearMap.ext fun x => hi ?_⟩,Subtype.ext (LinearMap.ext he)⟩
  refine ContinuousMap.ext fun s => ?_
  change ι (φ (R g x)) s = ι (U g (φ x)) s
  rw [hu,he,he,hc.1]

def identify (hi : Function.Injective ι) :
    IntertwiningMap R U ≃ₗ[ℂ] copies β b L R p {E} :=
  LinearEquiv.ofBijective _ (includeMap_bijective R U ι hu hr hi)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
