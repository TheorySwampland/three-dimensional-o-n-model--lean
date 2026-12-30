module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Frame
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Vector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The limiting reading of one root is covariant: a turned frame with the
turned strain reads the turned points with the same value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight affine)
open Stress.Fixed.Construction.Posterior (Controlled)
open Stress.Shear.Net.Law.Limit (Key Data color tests vector project Joint)
open scoped Topology

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) {M : ℝ} (t : Spacing)
variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}
variable {O : Stress.Tensor} {g₀ : SpinGroup 3}

private theorem control (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hk : 1 ≤ (k:ℝ)) (ω : Grid.Net.Public H) {y : Config 2 n}
    (r : NetRow S Q y t) : ∃ c₀ B₀ : ℝ, 0 < c₀ ∧ 1 ≤ B₀ ∧ ∀ i, Controlled
      (project Q color (tests W H k hk M 3 t ω blank (unitMass Q t.val) 0)) c₀ B₀ fun x => x i := by
  obtain ⟨c₀,B₀,h₀,h₁,h₂,_⟩ :=
    (recording W H k hk (M := M) t ω blank r.real hS hg hη hc hC r.exact).bounded
  exact ⟨c₀,B₀,h₀,h₁,h₂⟩

private theorem approximation (hQ : Q ∈ family S) (hS : IsRawField S) (hk : 1 ≤ (k:ℝ))
    (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (A : Stress.Tensor)
    (ω : Grid.Net.Public H) (u : ℝ) {c₀ B₀ c₁ B₁ : ℝ} (hc : 0 < c₀) (hB : 1 ≤ B₀)
    (hc₁ : 0 < c₁) (hB₁ : 1 ≤ B₁)
    (hq : ∀ i, Controlled (project Q color (tests W H k hk M 3 t ω blank u 0)) c₀ B₀
      fun x => x i)
    (hq' : ∀ i, Controlled (project Q color (tests W H k hk M 3 t (act H g₀ ω) blank u 0))
      c₁ B₁ fun x => x i) (p : MvPolynomial (Key (Grid.Net.Index k M)) ℝ) :
    (∫ x, |Stress.Shear.Net.Law.Limit.root (project Q color (tests W H k hk M 3 t ω blank u 0)) (layout W H k M ω) M
        (affine A (layout W H k M ω)) x -
          MvPolynomial.eval x (MvPolynomial.aeval (liftForm (label O)) p)|
        ∂(project Q color (tests W H k hk M 3 t ω blank u 0)).toMeasure) =
      ∫ x, |Stress.Shear.Net.Law.Limit.root (project Q color (tests W H k hk M 3 t (act H g₀ ω) blank u 0))
        (layout W H k M (act H g₀ ω)) M
          (affine (O * A * Oᵀ) (layout W H k M (act H g₀ ω))) x - MvPolynomial.eval x p|
        ∂(project Q color (tests W H k hk M 3 t (act H g₀ ω) blank u 0)).toMeasure := by
  have hc' : Continuous fun x => |Stress.Shear.Net.Law.Limit.root
      (project Q color (tests W H k hk M 3 t (act H g₀ ω) blank u 0))
        (layout W H k M (act H g₀ ω)) M
          (affine (O * A * Oᵀ) (layout W H k M (act H g₀ ω))) x - MvPolynomial.eval x p| :=
    ((root_regular hc₁ hB₁ hq' _ M _).1.sub (MvPolynomial.continuous_eval p)).abs
  rw [project_act W H k hk M 3 t hS hQ hO h₀ ω u] at hc' ⊢
  refine Eq.trans ?_ (integral_map (lift_continuous (label O)).measurable.aemeasurable
    hc'.aestronglyMeasurable).symm
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [eval_lift,root_lift (label O) hc hB hq M (fun m i => layout_included W H k ω m i)
    (fun m i b => layout_weight W H k hO h₀ A ω m i b) x]

/-- One value for the root and for its turned copy. -/
theorem root_turn (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hk : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hsize : 204 * t.val * M ≤ ρ) (Q : FieldLaw 2) (hO : Oᵀ * O = 1)
    (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (A : Stress.Tensor) (ω : Grid.Net.Public H)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Apart (2*ρ) y)
    (hy' : Apart (2*ρ) (fun i => O *ᵥ y i)) : ∃ V : ℝ,
      (∀ r : NetRow S Q y t, Tendsto (fun j => entry (r.b j) (r.z j)
        (Response.Root.root (XY.freeState (r.b j)) M (affine A (layout W H k M ω))
          (Grid.Net.table W (XY.freeState (r.b j)) H k (r.ℓ j) M ω)) l (r.w j)) atTop (𝓝 V)) ∧
      ∀ r : NetRow S Q (fun i => O *ᵥ y i) t, Tendsto (fun j => entry (r.b j) (r.z j)
        (Response.Root.root (XY.freeState (r.b j)) M
          (affine (O * A * Oᵀ) (layout W H k M (act H g₀ ω)))
          (Grid.Net.table W (XY.freeState (r.b j)) H k (r.ℓ j) M (act H g₀ ω))) l (r.w j))
            atTop (𝓝 V) := by
  have hk₁ : 1 ≤ (k:ℝ) := by linarith
  let X : NetRow S Q y t ⊕ NetRow S Q (fun i => O *ᵥ y i) t → ℕ → ℝ := Sum.elim
    (fun r j => entry (r.b j) (r.z j) (Response.Root.root (XY.freeState (r.b j)) M
      (affine A (layout W H k M ω)) (Grid.Net.table W (XY.freeState (r.b j)) H k (r.ℓ j) M ω))
        l (r.w j))
    (fun r j => entry (r.b j) (r.z j) (Response.Root.root (XY.freeState (r.b j)) M
      (affine (O * A * Oᵀ) (layout W H k M (act H g₀ ω)))
        (Grid.Net.table W (XY.freeState (r.b j)) H k (r.ℓ j) M (act H g₀ ω))) l (r.w j))
  suffices hX : ∃ V : ℝ, ∀ i, Tendsto (X i) atTop (𝓝 V) by
    obtain ⟨V,hV⟩ := hX
    exact ⟨V,fun r => hV (.inl r),fun r => hV (.inr r)⟩
  obtain ⟨A₁,hA₁,h₁⟩ := root_near W H k t ω hS hg hη hc hC hk hk₁ hM
    (affine A (layout W H k M ω)) hρ hρ' hsize Q l hy
  obtain ⟨A₂,hA₂,h₂⟩ := root_near W H k t (act H g₀ ω) hS hg hη hc hC hk hk₁ hM
    (affine (O * A * Oᵀ) (layout W H k M (act H g₀ ω))) hρ hρ' hsize Q l hy'
  rcases isEmpty_or_nonempty (NetRow S Q y t ⊕ NetRow S Q (fun i => O *ᵥ y i) t) with he | ⟨s⟩
  · exact ⟨0,fun i => (he.false i).elim⟩
  have hQ : Q ∈ family S := by
    rcases s with s | s
    · exact ⟨_,_,_,s.real⟩
    · exact ⟨_,_,_,s.real⟩
  have hcon (ω : Grid.Net.Public H) : ∃ c₀ B₀ : ℝ, 0 < c₀ ∧ 1 ≤ B₀ ∧ ∀ i, Controlled
      (project Q color (tests W H k hk₁ M 3 t ω blank (unitMass Q t.val) 0)) c₀ B₀
        fun x => x i := by
    rcases s with s | s
    · exact control W H k t hS hg hη hc hC hk₁ ω s
    · exact control W H k t hS hg hη hc hC hk₁ ω s
  obtain ⟨c₀,B₀,hc₀,hB₀,hq⟩ := hcon ω
  obtain ⟨c₁,B₁,hc₁,hB₁,hq'⟩ := hcon (act H g₀ ω)
  refine common_limit X fun ε hε => ?_
  let δ := ε/(A₁+A₂)
  have hδ : 0 < δ := by positivity
  have hAδ : (A₁+A₂)*δ = ε := mul_div_cancel₀ _ (by positivity)
  have hδ₁ : A₁*δ ≤ ε := by nlinarith [mul_pos hA₂ hδ]
  have hδ₂ : A₂*δ ≤ ε := by nlinarith [mul_pos hA₁ hδ]
  obtain ⟨p,hp⟩ := root_polynomial
    (project Q color (tests W H k hk₁ M 3 t (act H g₀ ω) blank (unitMass Q t.val) 0))
    (layout W H k M (act H g₀ ω)) M (affine (O * A * Oᵀ) (layout W H k M (act H g₀ ω)))
    (half_pos hδ)
  obtain ⟨_,hp'⟩ := (hp (fun _ => _)
    ⟨tendsto_const_nhds,c₁,B₁,hc₁,hB₁,hq',.of_forall fun _ => hq'⟩).exists
  have hp'' := hp'.trans_lt (half_lt_self hδ)
  have e := approximation W H k t hQ hS hk₁ hO h₀ A ω (unitMass Q t.val) hc₀ hB₀ hc₁ hB₁ hq hq' p
  obtain ⟨V,hV,hV'⟩ := polynomial_common (Q := Q) hS hg hη hc hC hρ color l
    (placed W H k t hk₁ hM hρ hsize ω (unitMass Q t.val) hy)
    (placed_turn W H k t hk₁ hM hρ hsize hO h₀ ω (unitMass Q t.val) hy')
    (fun m κ => mixedValue_turn hS hQ hO (color ∘ κ)
      (tests W H k hk₁ M 3 t ω blank (unitMass Q t.val) 0 ∘ κ) l y)
    (MvPolynomial.aeval (liftForm (label O)) p)
  refine ⟨V,?_⟩
  rintro (r | r)
  · exact (h₁ δ hδ _ (e.trans_lt hp'') V hV r).mono fun j hj => hj.trans hδ₁
  · refine (h₂ δ hδ p hp'' V (fun r => (hV' r).congr fun j => ?_) r).mono
      fun j hj => hj.trans hδ₂
    refine congrArg (fun F => entry (r.b j) (r.z j) F l (r.w j)) (funext fun σ => ?_)
    rw [eval_lift]
    exact congrArg (fun x => MvPolynomial.eval x p)
      (vector_act W H k hk₁ M 3 t hO h₀ ω (unitMass Q t.val) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
