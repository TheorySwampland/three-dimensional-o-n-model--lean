module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Motion
import Mathlib.Tactic.Ring

/-! Two families of tests and outer points with the same mixed values have the
same limits for every polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory
open QFTInfra.Foundation
open Stress.Shear.Net.Law.Limit (vector)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}
    {D : Type}

/-- The tests are compact and far from the separated outer points. -/
structure Placed (ρ : ℝ) (f : D → RealTest) (y : Config 2 n) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(f i)
  distinct : Function.Injective y
  outside : ∀ i k, ∀ x ∈ tsupport ⇑(f i), 4*ρ ≤ ‖x - y k‖
  apart : ∀ k k', k ≠ k' → 4*ρ ≤ ‖y k - y k'‖

private def Limits (S : LatticeFamily) (Q : FieldLaw 2) (l : D → Fin 2) (f : D → RealTest)
    (l' : Fin n → Fin 2) (y : Config 2 n) (p : MvPolynomial D ℝ) {m : ℕ} (κ : Fin m → D)
    (V : ℝ) : Prop :=
  ∀ r : Row S Q y, Tendsto (fun j => entry (r.b j) (r.z j)
    (fun σ => product S (r.a j) (r.z j) (l ∘ κ) (f ∘ κ) σ *
      MvPolynomial.eval (vector l f ((r.z j).val • S (r.a j) σ)) p) l' (r.w j)) atTop (𝓝 V)

variable {l : D → Fin 2} {f : D → RealTest} {l' : Fin n → Fin 2} {y : Config 2 n}

private theorem limits_const (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hρ : 0 < ρ) (h : Placed ρ f y) (a : ℝ) {m : ℕ} (κ : Fin m → D) :
    Limits S Q l f l' y (MvPolynomial.C a) κ (a * mixedValue Q (l ∘ κ) (f ∘ κ) l' y) := by
  intro r
  refine ((mixed_limit r.real hS hg hη hc hC (l ∘ κ) (fun i => h.compact (κ i)) l' h.distinct hρ
    (fun i k => h.outside (κ i) k) h.apart r.near).const_mul a).congr fun j => ?_
  refine (entry_smul (r.b j) (r.z j) a _ l' (r.w j)).symm.trans
    (congrArg (fun F => entry (r.b j) (r.z j) F l' (r.w j)) (funext fun σ => ?_))
  rw [MvPolynomial.eval_C]
  exact mul_comm _ _

private theorem limits_add (hS : IsRawField S) {p r : MvPolynomial D ℝ} {m : ℕ} {κ : Fin m → D}
    {V U : ℝ} (hV : Limits S Q l f l' y p κ V) (hU : Limits S Q l f l' y r κ U) :
    Limits S Q l f l' y (p + r) κ (V + U) := by
  have hcp (a z : Spacing) : Continuous (product S a z (l ∘ κ) (f ∘ κ)) :=
    continuous_finsetProd _ fun i _ => field_continuous hS a z _
  have hce (a z : Spacing) (p : MvPolynomial D ℝ) :
      Continuous fun σ => MvPolynomial.eval (vector l f (z.val • S a σ)) p :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => field_continuous hS a z _)
  intro s
  refine ((hV s).add (hU s)).congr fun j => ?_
  refine (entry_add (s.b j) (s.z j) (V := fun σ => product S (s.a j) (s.z j) (l ∘ κ) (f ∘ κ) σ *
    MvPolynomial.eval (vector l f ((s.z j).val • S (s.a j) σ)) p)
    (W := fun σ => product S (s.a j) (s.z j) (l ∘ κ) (f ∘ κ) σ *
    MvPolynomial.eval (vector l f ((s.z j).val • S (s.a j) σ)) r)
    ((hcp _ _).mul (hce _ _ _)) ((hcp _ _).mul (hce _ _ _)) l' (s.w j)).symm.trans
    (congrArg (fun F => entry (s.b j) (s.z j) F l' (s.w j)) (funext fun σ => ?_))
  rw [map_add,mul_add]

private theorem limits_mul {p : MvPolynomial D ℝ} {i : D} {m : ℕ} {κ : Fin m → D} {V : ℝ}
    (hV : Limits S Q l f l' y p (Fin.snoc κ i : Fin (m+1) → D) V) :
    Limits S Q l f l' y (p * MvPolynomial.X i) κ V := by
  intro r
  refine (hV r).congr fun j => ?_
  refine congrArg (fun F => entry (r.b j) (r.z j) F l' (r.w j)) (funext fun σ => ?_)
  simp only [product,Fin.prod_univ_castSucc,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last,
    map_mul,MvPolynomial.eval_X,vector]
  ring

/-- Equal mixed values give equal polynomial readings on all realizations. -/
theorem polynomial_common (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hρ : 0 < ρ) (l : D → Fin 2) {f f' : D → RealTest} (l' : Fin n → Fin 2)
    {y y' : Config 2 n} (h : Placed ρ f y) (h' : Placed ρ f' y')
    (he : ∀ (m : ℕ) (κ : Fin m → D),
      mixedValue Q (l ∘ κ) (f' ∘ κ) l' y' = mixedValue Q (l ∘ κ) (f ∘ κ) l' y)
    (p : MvPolynomial D ℝ) : ∃ V : ℝ,
      (∀ r : Row S Q y, Tendsto (fun j => entry (r.b j) (r.z j)
        (fun σ => MvPolynomial.eval (vector l f ((r.z j).val • S (r.a j) σ)) p) l' (r.w j))
          atTop (𝓝 V)) ∧
      ∀ r : Row S Q y', Tendsto (fun j => entry (r.b j) (r.z j)
        (fun σ => MvPolynomial.eval (vector l f' ((r.z j).val • S (r.a j) σ)) p) l' (r.w j))
          atTop (𝓝 V) := by
  have key : ∀ (m : ℕ) (κ : Fin m → D), ∃ V : ℝ,
      Limits S Q l f l' y p κ V ∧ Limits S Q l f' l' y' p κ V := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro m κ
      refine ⟨_,limits_const hS hg hη hc hC hρ h a κ,?_⟩
      rw [← he m κ]
      exact limits_const hS hg hη hc hC hρ h' a κ
    | add p r hp hr =>
      intro m κ
      obtain ⟨V,hV,hV'⟩ := hp m κ
      obtain ⟨U,hU,hU'⟩ := hr m κ
      exact ⟨V+U,limits_add hS hV hU,limits_add hS hV' hU'⟩
    | mul_X p i hp =>
      intro m κ
      obtain ⟨V,hV,hV'⟩ := hp (m+1) (Fin.snoc κ i)
      exact ⟨V,limits_mul hV,limits_mul hV'⟩
  obtain ⟨V,hV,hV'⟩ := key 0 Fin.elim0
  refine ⟨V,fun r => (hV r).congr fun j => ?_,fun r => (hV' r).congr fun j => ?_⟩
  all_goals simp only [product,Finset.univ_eq_empty,Finset.prod_empty,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
