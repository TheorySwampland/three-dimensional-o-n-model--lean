module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Reference

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Internal characters, exchange of spin labels and the spatial
inversion parity commute with angular differentiation. Each relation
is therefore determined by the original single component. -/

open Stress.Visible.Spin
open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {V : Family (Space G Δ)}
    {T W : Family (Primary G Δ 3)} {a b i j : Fin 3}

variable {n : ℕ} {l m : Fin n → Fin 2} {k r : ℝ}
    {x y : Space G Δ} {c : Fixed.Part}

def Rule (l m : Fin n → Fin 2) (k r : ℝ) (x : Space G Δ) : Prop :=
  ∀ z : Config 2 n, Good z → Good (r • z) →
    ⟪x,state G Δ l z⟫_ℝ = k * ⟪x,state G Δ m (r • z)⟫_ℝ

theorem Rule.sub (hx : Rule l m k r x) (hy : Rule l m k r y) (a : ℝ) :
    Rule l m k r (x - a • y) := by
  intro z hz hr
  rw [inner_sub_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    hx z hz hr,hy z hz hr]
  ring

def ruleSpace (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l m : Fin n → Fin 2) (k r : ℝ) : Submodule ℝ (Primary G Δ 3) where
  carrier := {x | Rule l m k r x.val}
  zero_mem' := by
    intro z _ _
    simp
  add_mem' := by
    intro x y hx hy z hz hr
    simp only [Submodule.coe_add,inner_add_left,hx z hz hr,hy z hz hr,mul_add]
  smul_mem' := by
    intro a x hx z hz hr
    simp only [Submodule.coe_smul,real_inner_smul_left,hx z hz hr,mul_left_comm a k]

theorem rule_J (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hij : i ≠ j) {x : Primary G Δ 3}
    (hx : x ∈ ruleSpace G Δ l m k r) :
    J hc hb 3 hij x ∈ ruleSpace G Δ l m k r := by
  intro z hz hr
  rw [J_state hc hb hij x l hz,J_state hc hb hij x m hr]
  have h₁ := (hasDerivAt_const (0:ℝ) x.val).inner ℝ (turn_deriv_state hc hij l hz)
  have h₂ := (hasDerivAt_const (0:ℝ) x.val).inner ℝ (turn_deriv_state hc hij m hr)
  rw [inner_zero_left,add_zero] at h₁ h₂
  refine h₁.unique ((h₂.const_mul k).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  have he : plane i j t ∘ (r • z) = r • (plane i j t ∘ z) := by
    funext u
    simp only [Function.comp_apply,Pi.smul_apply,← plane_mulVec,Matrix.mulVec_smul]
  dsimp only
  rw [turn_state hc hij t l hz,turn_state hc hij t m hr,he]
  exact hx _ (hz.plane hij t) (he ▸ hr.plane hij t)

theorem rule_entries (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T)
    (h : Rule l m k r (component c T)) :
    ∀ a b, Rule l m k r (T a b).val := by
  refine generate hT (ruleSpace G Δ l m k r)
    (fun _ hx => rule_J hc hb (by decide : (0:Fin 3) ≠ 1) hx)
    (fun _ hx => rule_J hc hb (by decide : (0:Fin 3) ≠ 2) hx)
    (fun _ hx => rule_J hc hb (by decide : (1:Fin 3) ≠ 2) hx) ?_
  cases c
  · exact Or.inr h
  · exact Or.inl h

def Neutral (x : Space G Δ) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2),
    (¬Balanced l → Rule l l 0 1 x) ∧
    (∀ e : Equiv.Perm (Fin 2), Rule l (e ∘ l) 1 1 x) ∧ Rule l l 1 (-1) x

theorem Neutral.sub (hx : Neutral x) (hy : Neutral y) (a : ℝ) :
    Neutral (x - a • y) := by
  intro n l
  exact ⟨fun h => ((hx l).1 h).sub ((hy l).1 h) a,
    fun e => ((hx l).2.1 e).sub ((hy l).2.1 e) a, (hx l).2.2.sub (hy l).2.2 a⟩

theorem neutral_entries (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (h : Neutral (component c T)) :
    ∀ a b, Neutral (T a b).val := by
  intro a b n l
  exact ⟨fun hl => rule_entries hc hb hT ((h l).1 hl) a b,
    fun e => rule_entries hc hb hT ((h l).2.1 e) a b,
    rule_entries hc hb hT (h l).2.2 a b⟩

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
