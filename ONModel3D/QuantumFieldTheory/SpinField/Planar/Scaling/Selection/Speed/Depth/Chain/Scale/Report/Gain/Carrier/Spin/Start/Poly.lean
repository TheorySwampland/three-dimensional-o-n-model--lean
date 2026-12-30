module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Means of letter functions are polynomials in the private
probabilities. Hence they are continuous and local functions of the
spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed Meet
open Recovery.Layer.Band.Tree (one combine child)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℓ M ρ r : ℕ}

theorem pick_mean (U : Sensor Ω A) (σ : Ω) {I : Type} [Fintype I] {c : I → Site}
    (hc : Function.Injective c) (g : (I → A) → ℝ) {u : Fintype (I → A)} :
    ∫ w, g (w ∘ c) ∂U.given σ = ∑ y : I → A, (∏ i, (U.read σ (c i)).mass (y i))*g y := by
  obtain rfl : u = Pi.instFintype := Subsingleton.elim _ _
  let f (y : I → A) (i : I) (w : Site → A) : ℝ := if w (c i) = y i then 1 else 0
  have hf (y : I → A) (i : I) : DependsOn (f y i) (({c i} : Finset Site) : Set Site) := fun w w' h => by
    change (if w (c i) = y i then (1:ℝ) else 0) = if w' (c i) = y i then 1 else 0
    rw [h (c i) (by simp)]
  have hp (w : Site → A) (y : I → A) : ∏ i, f y i w = if w ∘ c = y then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun i _ => ite_eq_left (congrFun h i)
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have he (w : Site → A) : g (w ∘ c) = ∑ y : I → A, g y*∏ i, f y i w := by
    simp only [hp,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  have hz (y : I → A) := zone_prod U σ univ (V := fun i => {c i}) (f := f y)
    (fun i _ j _ h => Finset.disjoint_singleton.mpr fun e => h (hc e)) fun i _ => hf y i
  simp only [he]
  rw [integral_finsetSum _ fun y _ => (word_integrable (hz y).1 _).const_mul _]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul,(hz y).2,mul_comm]
  refine congrArg (·*g y) (prod_congr rfl fun i _ => ?_)
  refine (letter_mean U σ (c i) fun a => if a = y i then (1:ℝ) else 0).trans ?_
  simp

/-- The new letter as a mean over the old letters. -/
theorem block_mean (P : Recovery.Letter.Sensor A 0 ℓ) (T : Site → Word A M → Law A) (σ : Ω) (i : Site)
    (a : A) : ((one P M T).output.read σ i).mass a =
      ∫ w, (T i (block M i w)).mass a ∂(reader P).given σ := by
  have hc : Function.Injective (child M i) := fun x y h => Subtype.ext (add_left_cancel h)
  change (((Law.array fun e => P.read σ (child M i e)).bind (T i)).mass a) = _
  rw [Law.bind_mass]
  exact (pick_mean (reader P) σ hc fun y => (T i y).mass a).symm

/-- A letter mean is a polynomial in the probabilities of its letters. -/
theorem poly {V : Finset Site} {f : (Site → A) → ℝ} (hf : DependsOn f (V : Set Site)) :
    ∃ g : (↥V → A) → ℝ, ∀ (U : Sensor Ω A) (σ : Ω),
      ∫ w, f w ∂U.given σ = ∑ y, (∏ i : ↥V, (U.read σ i.val).mass (y i))*g y := by
  obtain ⟨g,hg⟩ := read_word hf
  refine ⟨g,fun U σ => ?_⟩
  simp only [hg]
  exact pick_mean U σ Subtype.val_injective g

theorem poly_continuous {U : Sensor Ω A} (hU : ∀ i a, Continuous fun σ => (U.read σ i).mass a)
    {V : Finset Site} {f : (Site → A) → ℝ} (hf : DependsOn f (V : Set Site)) :
    Continuous fun σ => ∫ w, f w ∂U.given σ := by
  obtain ⟨g,hg⟩ := poly hf
  simp only [hg]
  exact continuous_finsetSum _ fun y _ => (continuous_finsetProd _ fun i _ => hU _ _).mul
    continuous_const

theorem poly_support (P : Recovery.Letter.Sensor A 0 ℓ) {V : Finset Site} {R : ℕ}
    (hV : ∀ i ∈ V, Stress.Fixed.Construction.Mesh.Root.Block.tile 0 ℓ i ⊆ box R)
    {f : (Site → A) → ℝ} (hf : DependsOn f (V : Set Site)) :
    DependsOn (fun σ => ∫ w, f w ∂(reader P).given σ) (box R : Set Site) := by
  obtain ⟨g,hg⟩ := poly hf
  intro σ τ h
  simp only [hg]
  exact sum_congr rfl fun y _ => congrArg (·*g y) (prod_congr rfl fun i _ =>
    P.support i.val (y i) fun x hx => h x (hV i.val i.property hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
