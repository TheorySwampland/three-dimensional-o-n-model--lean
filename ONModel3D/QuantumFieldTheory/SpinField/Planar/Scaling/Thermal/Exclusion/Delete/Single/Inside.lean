module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Angle

/-! The observed side consists of the recorded annulus plus the side
carrying the surviving wall. Beyond the annulus one common reflection
preserves the entire weight, including the bonds to its far rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open LayerBridge.Twist (graphWeight)
open Stress.Fixed.Construction.WallGate (region mem_region)
open Stress.Fixed.Construction.WallGate.Angle (start stop)
open Arm.Uncolored (reflect turn)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {A S U V Λ : Finset Site} {w : BondState A} {q : Site → Site} {z : Site}
  {i : Fin 2} {J L : LatticeBond → ℝ}

structure Layout (A S U V : Finset Site) : Prop where
  contains : A ⊆ S
  near : U ⊆ A
  far : V ⊆ A
  disjoint : Disjoint U V
  seam : ∀ e ∈ internalBonds S, e ∉ internalBonds A →
    (e.1 ∈ A → e.1 ∈ V) ∧ (target e ∈ A → target e ∈ V)

def Front (Λ S U : Finset Site) : Prop :=
  ∀ e ∈ internalBonds Λ, ¬ (e.1 ∈ S ∧ target e ∈ S) →
    (e.1 ∈ S → e.1 ∈ U) ∧ (target e ∈ S → target e ∈ U)

theorem Front.graph (h : Front Λ S U)
    (L : LatticeBond → ℝ) :
    Arm.Uncolored.Boundary (region Λ S) (start Λ) (stop Λ) (fun e => L e.val) (region Λ U) := by
  intro e _ he
  simp only [mem_region, start, stop] at he ⊢
  exact h e.val e.property he

theorem Grouping.cancel_full (h : Grouping w i U V q z) (hg : Layout A S U V)
    {r : Site → Bool} {σ τ : SpinConfiguration 2} (hf : Reflection S i (r ∘ q) σ τ)
    (J : LatticeBond → ℝ) :
    likelihood J w τ * weight J S τ = likelihood J w σ * weight J S σ := by
  have he (e : LatticeBond) (hm : e ∈ internalBonds S \ internalBonds A) :
      energy J τ e = energy J σ e := by
    obtain ⟨hs,ha⟩ := Finset.mem_sdiff.mp hm
    have hq (x : Site) (hx : x ∈ A → x ∈ V) : q x = z := by
      by_cases hmem : x ∈ A
      · exact h.rim x (hx hmem)
      · exact h.far x hmem
    obtain ⟨hu,hv⟩ := hg.seam e hs ha
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hf.value_eq hs j (fun _ => congrArg r ((hq _ hu).trans (hq _ hv).symm))]
  have hprod (ρ : SpinConfiguration 2) : weight J S ρ =
      weight J A ρ * ∏ e ∈ internalBonds S \ internalBonds A, energy J ρ e := by
    rw [mul_comm]
    exact (Finset.prod_sdiff (XY.Current.internal_mono hg.contains)).symm
  rw [hprod τ, hprod σ, ← mul_assoc, ← mul_assoc, h.cancel hg.contains hf,
    Finset.prod_congr rfl he]

theorem energy_read (J : LatticeBond → ℝ) (a : ↥Λ → Circle) (i : Fin 2)
    (e : ↥(internalBonds Λ)) :
    energy J (read i a) e.val =
      Real.exp (J e.val * XY.re (a (start Λ e) / a (stop Λ e))) := by
  have hu (j : Fin 2) : value (read i a) j e.val =
      (if j = i then XY.im (a (start Λ e)) else XY.re (a (start Λ e))) *
      (if j = i then XY.im (a (stop Λ e)) else XY.re (a (stop Λ e))) :=
    congrArg₂ (· * ·) (coord a (start Λ e) i j) (coord a (stop Λ e) i j)
  rw [energy, Fin.prod_univ_two, ← Real.exp_add, hu, hu, XY.real_div, mul_add]
  fin_cases i <;> simp [add_comm]

theorem inside_weight (hS : S ⊆ Λ) (h : ∀ e ∈ internalBonds S, L e = J e)
    (a : ↥Λ → Circle) (i : Fin 2) :
    graphWeight (start Λ) (stop Λ)
      (Arm.Uncolored.inside (region Λ S) (start Λ) (stop Λ) (fun e => L e.val)) a =
      weight J S (read i a) := by
  have he (e : ↥(internalBonds Λ)) :
      Real.exp (Arm.Uncolored.inside (region Λ S) (start Λ) (stop Λ) (fun e => L e.val) e *
        XY.re (a (start Λ e) / a (stop Λ e))) =
        if e.val ∈ internalBonds S then energy J (read i a) e.val else 1 := by
    rw [energy_read J a i e]
    simp only [Arm.Uncolored.inside, mem_region, start, stop, ← mem_internal]
    split
    · rename_i hm
      rw [h _ hm]
    · rw [zero_mul, Real.exp_zero]
  rw [graphWeight, Real.exp_sum]
  simp_rw [he]
  rw [Finset.prod_coe_sort _ (fun e =>
    if e ∈ internalBonds S then energy J (read i a) e else 1),
    ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (XY.Current.internal_mono hS)]
  rfl

/-- On the larger angular graph use only labels belonging to the
annulus. -/
def Grouping.lift (h : Grouping w i U V q z) (hA : A ⊆ Λ) : ↥Λ → ↥Λ :=
  fun x => ⟨q x.val, hA (h.maps _)⟩

theorem Grouping.cancel_angle (h : Grouping w i U V q z) (hg : Layout A S U V)
    (hS : S ⊆ Λ) (hl : ∀ e ∈ internalBonds S, L e = J e)
    (a : ↥Λ → Circle) (r : ↥Λ → Bool) :
    let W := graphWeight (start Λ) (stop Λ)
      (Arm.Uncolored.inside (region Λ S) (start Λ) (stop Λ) (fun e => L e.val))
    let b := Arm.Uncolored.flip (h.lift (hg.contains.trans hS)) r a
    likelihood J w (read i b) * W b = likelihood J w (read i a) * W a := by
  intro W b
  let r' (x : Site) := if hx : x ∈ Λ then r ⟨x,hx⟩ else false
  have hr : Reflection S i (r' ∘ q) (read i a) (read i b) := by
    intro x hx j
    have he := coord_flip (h.lift (hg.contains.trans hS)) r a ⟨x,hS hx⟩ i j
    simpa only [Function.comp_apply, r', dite_eq_left (hS (hg.contains (h.maps x))),
      Grouping.lift] using he
  unfold W
  rw [inside_weight hS hl, inside_weight hS hl]
  exact h.cancel_full hg hr J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
