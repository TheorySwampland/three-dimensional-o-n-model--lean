module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Vector
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A polynomial of finitely many smeared fields does not change in first
moment when the tests move to their limits. For fixed tests its readings by
outer spins converge to a value which depends only on the limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Scaling.FirstZero Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Motion Joint vector project project_integral)
open scoped Topology OnePoint

variable {D : Type}

theorem motion_const {g : ℕ → RealTest} {f : RealTest} (h : Motion g f) :
    Motion (fun _ => f) f := by
  obtain ⟨p,hp,_⟩ := h.uniform
  refine ⟨h.compact,fun _ => h.compact,p,hp,fun ε hε => .of_forall fun _ y => ?_⟩
  rw [sub_self,abs_zero]
  exact mul_nonneg hε.le (hp.2 y)

theorem polynomial_motion [Fintype D] {X : ℕ → FieldLaw 2} {Q : FieldLaw 2}
    (hm : ∀ n, RegularLaw (X n))
    (hl : HasFieldLimit atTop X Q) (l : D → Fin 2) {g : ℕ → D → RealTest} {f : D → RealTest}
    (hg : ∀ i, Motion (fun n => g n i) (f i)) (p : MvPolynomial D ℝ) :
    Tendsto (fun j => ∫ ω, |MvPolynomial.eval (vector l (g j) ω) p -
      MvPolynomial.eval (vector l f ω) p| ∂(X j).toMeasure) atTop (𝓝 0) := by
  let L : D ⊕ D → Fin 2 := Sum.elim l l
  let G (j : ℕ) : D ⊕ D → RealTest := Sum.elim (g j) f
  let F : D ⊕ D → RealTest := Sum.elim f f
  have hG : ∀ i, Motion (fun j => G j i) (F i) := by
    rintro (i | i)
    · exact hg i
    · exact motion_const (hg i)
  obtain ⟨P,c,B,hP,hq,hp⟩ := (Limit.joint hm hl L hG).path
  let r := MvPolynomial.rename (Sum.inl : D → D ⊕ D) p - MvPolynomial.rename Sum.inr p
  have hr (x : D ⊕ D → ℝ) : MvPolynomial.eval x r =
      MvPolynomial.eval (x ∘ Sum.inl) p - MvPolynomial.eval (x ∘ Sum.inr) p := by
    simp only [r,map_sub,MvPolynomial.eval_rename]
  have hlim := hP.tendsto_integral (polynomial_tame hP r).abs
  have hcont : Continuous fun x : D ⊕ D → ℝ => |MvPolynomial.eval x r| :=
    (MvPolynomial.continuous_eval r).abs
  have hzero : (∫ x, |MvPolynomial.eval x r| ∂(P ∞).toMeasure) = 0 := by
    rw [hq,project_integral L F hcont]
    simp only [hr]
    refine integral_eq_zero_of_ae (.of_forall fun ω => ?_)
    have : vector L F ω ∘ Sum.inl = vector L F ω ∘ Sum.inr := rfl
    simp only [this,sub_self,abs_zero,Pi.zero_apply]
  rw [hzero] at hlim
  refine hlim.congr' (hp.mono fun j hj => ?_)
  rw [hj,project_integral L (G j) hcont]
  simp only [hr]
  rfl

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}

/-- The data of one realization with moving outer points. -/
structure Row (S : LatticeFamily) (Q : FieldLaw 2) (y : Config 2 n) where
  b : ℕ → Length.Band
  a : ℕ → Spacing
  z : ℕ → Spacing
  w : ℕ → Fin n → Site
  real : Realization S b a z Q
  near : Tendsto (fun j => position (a j) ∘ w j) atTop (𝓝 y)

theorem entry_add (b : Length.Band) (z : Spacing) {V W : SpinConfiguration 2 → ℝ}
    (hv : Continuous V) (hw : Continuous W) {N : ℕ} (l : Fin N → Fin 2) (w : Fin N → Site) :
    entry b z (fun σ => V σ + W σ) l w = entry b z V l w + entry b z W l w := by
  have hp := word_continuous l w
  have h₁ : Integrable (fun σ => V σ * ∏ k, (σ (w k)).val (l k)) (XY.freeState b).toMeasure :=
    (hv.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun σ => W σ * ∏ k, (σ (w k)).val (l k)) (XY.freeState b).toMeasure :=
    (hw.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Eq.trans (congrArg (z.val^N * ·) ?_) (mul_add _ _ _)
  exact (integral_congr_ae (.of_forall fun σ => add_mul _ _ _)).trans (integral_add h₁ h₂)

theorem entry_smul (b : Length.Band) (z : Spacing) (c : ℝ) (W : SpinConfiguration 2 → ℝ)
    {N : ℕ} (l : Fin N → Fin 2) (w : Fin N → Site) :
    entry b z (fun σ => c * W σ) l w = c * entry b z W l w := by
  unfold entry
  simp only [mul_assoc c]
  rw [integral_const_mul]
  ring

theorem field_continuous (hS : IsRawField S) (a z : Spacing) (f : SpinTest 2) :
    Continuous fun σ => (z.val • S a σ) f :=
  (continuous_const.mul ((continuous_eval_const (F := Field 2) f).comp (hS.continuous a)))

theorem polynomial_limit (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (l : D → Fin 2) {f : D → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i))
    (l' : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y) (hρ : 0 < ρ)
    (hsep : ∀ i k, ∀ x ∈ tsupport ⇑(f i), 4*ρ ≤ ‖x - y k‖)
    (hself : ∀ k k', k ≠ k' → 4*ρ ≤ ‖y k - y k'‖) (p : MvPolynomial D ℝ) :
    ∃ V : ℝ, ∀ r : Row S Q y, Tendsto (fun j => entry (r.b j) (r.z j)
      (fun σ => MvPolynomial.eval (vector l f ((r.z j).val • S (r.a j) σ)) p) l' (r.w j))
        atTop (𝓝 V) := by
  suffices h : ∀ (m : ℕ) (κ : Fin m → D), ∃ V : ℝ, ∀ r : Row S Q y,
      Tendsto (fun j => entry (r.b j) (r.z j)
        (fun σ => product S (r.a j) (r.z j) (l ∘ κ) (f ∘ κ) σ *
          MvPolynomial.eval (vector l f ((r.z j).val • S (r.a j) σ)) p) l' (r.w j)) atTop (𝓝 V) by
    obtain ⟨V,hV⟩ := h 0 Fin.elim0
    refine ⟨V,fun r => (hV r).congr fun j => ?_⟩
    simp only [product,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
  have hcp {m : ℕ} (κ : Fin m → D) (a z : Spacing) :
      Continuous (product S a z (l ∘ κ) (f ∘ κ)) :=
    continuous_finsetProd _ fun i _ => field_continuous hS a z _
  have hce (a z : Spacing) (p : MvPolynomial D ℝ) :
      Continuous fun σ => MvPolynomial.eval (vector l f (z.val • S a σ)) p :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => field_continuous hS a z _)
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro m κ
    refine ⟨a * mixedValue Q (l ∘ κ) (f ∘ κ) l' y,fun r => ?_⟩
    refine ((mixed_limit r.real hS hg hη hc hC (l ∘ κ) (fun i => hf (κ i)) l' hy hρ
      (fun i k => hsep (κ i) k) hself r.near).const_mul a).congr fun j => ?_
    refine (entry_smul (r.b j) (r.z j) a _ l' (r.w j)).symm.trans
      (congrArg (fun F => entry (r.b j) (r.z j) F l' (r.w j)) (funext fun σ => ?_))
    rw [MvPolynomial.eval_C]
    exact mul_comm _ _
  | add p r hp hr =>
    intro m κ
    obtain ⟨V,hV⟩ := hp m κ
    obtain ⟨U,hU⟩ := hr m κ
    refine ⟨V+U,fun s => ((hV s).add (hU s)).congr fun j => ?_⟩
    refine (entry_add (s.b j) (s.z j) (V := fun σ => product S (s.a j) (s.z j) (l ∘ κ) (f ∘ κ) σ *
      MvPolynomial.eval (vector l f ((s.z j).val • S (s.a j) σ)) p)
      (W := fun σ => product S (s.a j) (s.z j) (l ∘ κ) (f ∘ κ) σ *
      MvPolynomial.eval (vector l f ((s.z j).val • S (s.a j) σ)) r)
      ((hcp κ _ _).mul (hce _ _ _)) ((hcp κ _ _).mul (hce _ _ _)) l' (s.w j)).symm.trans
      (congrArg (fun F => entry (s.b j) (s.z j) F l' (s.w j)) (funext fun σ => ?_))
    rw [map_add,mul_add]
  | mul_X p i hp =>
    intro m κ
    obtain ⟨V,hV⟩ := hp (m+1) (Fin.snoc κ i)
    refine ⟨V,fun r => (hV r).congr fun j => ?_⟩
    refine congrArg (fun F => entry (r.b j) (r.z j) F l' (r.w j)) (funext fun σ => ?_)
    simp only [product,Fin.prod_univ_castSucc,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last,
      map_mul,MvPolynomial.eval_X,vector]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
