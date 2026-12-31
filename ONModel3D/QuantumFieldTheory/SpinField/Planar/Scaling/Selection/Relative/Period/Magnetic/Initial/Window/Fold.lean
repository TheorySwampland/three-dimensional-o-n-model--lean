module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic

/-! Integrate a list of compact magnetic windows one at a time.
The folded expression is meaningful on arbitrary scalar functions
of point monomials. The compact moment theorem supplies absolute
integrability when all the blocks are present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open MeasureTheory Network Critical Finset
open Mobius.Table (monic monic_append)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (mass append_volume)
open QFTInfra.Foundation (Config)
open scoped Classical

variable {n : ℕ} (b : Block)

def density (H : Mobius.Table → ℝ) (x : Config 2 b.n) :=
  H (monic b.l x) * mass b.f x

def integrate (H : Mobius.Table → ℝ) := ∫ x, density b H x

def fused : ∀ {n : ℕ}, (Fin n → Block) → Block
  | 0, _ => b
  | _+1, p => (p 0).join (fused (Fin.tail p))

def fold : ∀ {n : ℕ}, (Fin n → Block) → (Mobius.Table → ℝ) → ℝ
  | 0, _, H => integrate b H
  | _+1, p, H => integrate (p 0) fun z => fold (Fin.tail p) (fun t => H (z*t))

theorem fold_mul (p : Fin n → Block) (H : Mobius.Table → ℝ) (r : ℝ) :
    fold b p (fun t => H t * r) = fold b p H * r := by
  induction n generalizing H with
  | zero =>
    rw [fold,fold,integrate,integrate,← integral_mul_const]
    exact integral_congr_ae (.of_forall fun _ => mul_right_comm _ _ _)
  | succ n ih =>
    rw [fold,fold,integrate,integrate,← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [density]
    rw [ih,mul_right_comm]

theorem fused_compact {b : Block} (hb : b.compact)
    {p : Fin n → Block} (hp : ∀ i, (p i).compact) :
    (fused b p).compact := by
  induction n with
  | zero => exact hb
  | succ n ih => exact Block.compact_join (hp 0) (ih (p := Fin.tail p) fun i => hp i.succ)

theorem fused_value (p : Fin n → Block) (ω : Field 2) :
    (fused b p).value ω = (∏ i, (p i).value ω) * b.value ω := by
  induction n with
  | zero => rw [fused,prod_of_isEmpty,one_mul]
  | succ n ih =>
    rw [fused,Block.value_join,ih,Fin.prod_univ_succ,mul_assoc]
    rfl

theorem split (a : Block) (H : Mobius.Table → ℝ)
    (hi : Integrable (density (a.join b) H)) :
    (∀ᵐ x, Integrable (density b (fun t => H (monic a.l x * t) * mass a.f x))) ∧
    integrate (a.join b) H =
      ∫ x, integrate b (fun t => H (monic a.l x * t) * mass a.f x) := by
  let F := density (a.join b) H
  let e := fun p : Config 2 a.n × Config 2 b.n => Fin.append p.1 p.2
  let G := fun p : Config 2 a.n × Config 2 b.n =>
    density b (fun t => H (monic a.l p.1 * t) * mass a.f p.1) p.2
  have he : MeasurePreserving e := append_volume
  have hg : F ∘ e = G := by
    funext p
    simp only [F,e,G,Function.comp_apply,density,Block.join,mass,monic_append,Fin.prod_univ_add,
      Fin.append_left,Fin.append_right,mul_assoc]
  have hG : Integrable G := hg ▸ he.integrable_comp_of_integrable hi
  have hf : AEStronglyMeasurable F (Measure.map e volume) :=
    he.map_eq.symm ▸ hi.aestronglyMeasurable
  have h' : (∫ p, G p) = integrate (a.join b) H := by
    rw [← hg]
    exact (integral_map he.measurable.aemeasurable hf).symm.trans
      (congrArg (fun ρ => ∫ x, F x ∂ρ) he.map_eq)
  rw [Measure.volume_eq_prod] at hG
  exact ⟨(integrable_prod_iff hG.aestronglyMeasurable).mp hG |>.1,
    h'.symm.trans (integral_prod G hG)⟩

theorem fold_eq (p : Fin n → Block) (H : Mobius.Table → ℝ)
    (hi : Integrable (density (fused b p) H)) :
    fold b p H = integrate (fused b p) H := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    rw [fused] at hi ⊢
    obtain ⟨hs,he⟩ := split _ _ _ hi
    rw [he,fold,integrate]
    refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    rw [← ih _ _ hx,fold_mul]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
