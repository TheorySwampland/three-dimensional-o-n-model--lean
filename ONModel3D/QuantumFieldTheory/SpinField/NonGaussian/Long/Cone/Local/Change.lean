module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Smooth

/-! Both leg windows of a path with two marks may be changed, at the cost of the ratios of the potentials at the marks. A partition of the marks into cells of small diameter is additive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped Topology ENNReal
variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G a b f κ φ ψ : Space → ℝ} {α ρ d K : ℝ}


/-- A reading between two leg windows from its other end. -/
theorem read_flip (N : Medium) (κ f : Space → ℝ) (l : List (Space → ℝ)) :
    N.read (N.spot κ) l f = N.read (N.spot f) l.reverse κ := by
  let c := ENNReal.ofReal (1/(N.volume^2*N.unit))
  have hs (h : Space → ℝ) : N.spot h = fun y => c*N.raw h y := funext fun y => N.spot_eq h y
  have h₁ (σ τ : N.I → ℝ≥0∞) (m : List (N.I → ℝ≥0∞)) : load N.graph (fun y => c*σ y) m τ N.q = c*load N.graph σ m τ N.q := by
    simp only [load,Order.mass,Order.start,mul_assoc]
    rw [← Finset.mul_sum,mul_div_assoc]
  rw [Medium.read,Medium.read,hs κ,hs f,h₁,h₁,load_reverse _ N.nonneg,List.map_reverse]

/-- Both leg windows are changed at once. -/
theorem change_legs (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α)
    (hS : ∀ κ, Window κ ρ → Start 𝒰 M ρ fun i => (M i).spot κ) (hκ : Window κ ρ) (hf : Window f ρ) (ha : Base a ρ) (hb : Base b ρ)
    (hφ : Window φ ρ) (hψ : Window ψ ρ) :
    Below 𝒰 (fun i => (M i).read ((M i).spot κ) [φ,ψ] f)
      (fun i => (M i).read ((M i).spot a) [trade G a κ φ,trade G b f ψ] b) ∧
    Below 𝒰 (fun i => (M i).read ((M i).spot a) [trade G a κ φ,trade G b f ψ] b)
      (fun i => (M i).read ((M i).spot κ) [φ,ψ] f) := by
  have hψ' := hb.trade_window hG hψ hf.continuous (Order.Window.compact hf) hf.nonneg
  have s₁ := (hS κ hκ).swap hM hG hα hb (l := [φ]) (.single hφ) hψ hf (L := fun i => [(M i).mark φ]) fun i => .refl (M i) [φ]
  have s₂ := (hS b hb.window).swap hM hG hα ha (l := [trade G b f ψ]) (.single hψ') hφ hκ
    (L := fun i => [(M i).mark (trade G b f ψ)]) fun i => .refl (M i) [trade G b f ψ]
  have e₁ (i : ι) : (M i).read ((M i).spot κ) [φ,trade G b f ψ] b = (M i).read ((M i).spot b) [trade G b f ψ,φ] κ := read_flip ..
  have e₂ (i : ι) : (M i).read ((M i).spot b) [trade G b f ψ,trade G a κ φ] a =
      (M i).read ((M i).spot a) [trade G a κ φ,trade G b f ψ] b := read_flip ..
  have t₁ : Below 𝒰 (fun i => (M i).read ((M i).spot κ) [φ,ψ] f) (fun i => (M i).read ((M i).spot κ) [φ,trade G b f ψ] b) := s₁.1
  have t₁' : Below 𝒰 (fun i => (M i).read ((M i).spot κ) [φ,trade G b f ψ] b) (fun i => (M i).read ((M i).spot κ) [φ,ψ] f) := s₁.2
  have t₂ : Below 𝒰 (fun i => (M i).read ((M i).spot b) [trade G b f ψ,φ] κ)
    (fun i => (M i).read ((M i).spot b) [trade G b f ψ,trade G a κ φ] a) := s₂.1
  have t₂' : Below 𝒰 (fun i => (M i).read ((M i).spot b) [trade G b f ψ,trade G a κ φ] a)
    (fun i => (M i).read ((M i).spot b) [trade G b f ψ,φ] κ) := s₂.2
  simp only [← e₁,e₂] at t₂ t₂'
  exact ⟨t₁.trans t₂,t₂'.trans t₁'⟩

theorem mark_sum (N : Medium) {T : Type*} (A : Finset T) {χ : T → Space → ℝ} (hχ : ∀ p x, 0 ≤ χ p x) (h : ∀ x, ∑ p ∈ A, χ p x = φ x)
    (y : N.I) : N.mark φ y = ∑ p ∈ A, N.mark (χ p) y := by
  have := N.volume_pos
  have := N.time_pos
  simp only [Medium.mark]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => div_nonneg (hχ p _) (by positivity),← Finset.sum_div,h]

theorem quad_first {I T : Type*} [Fintype I] (C : Finset T) (A Ψ B : I → ℝ≥0∞) (Φ : T → I → ℝ≥0∞) (F : I → I → I → I → ℝ≥0∞) :
    ∑ c, A c*∑ x, (∑ p ∈ C, Φ p x)*∑ y, Ψ y*∑ d, B d*F c x y d = ∑ p ∈ C, ∑ c, A c*∑ x, Φ p x*∑ y, Ψ y*∑ d, B d*F c x y d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_mul ..)

theorem quad_second {I T : Type*} [Fintype I] (C : Finset T) (A Φ B : I → ℝ≥0∞) (Ψ : T → I → ℝ≥0∞) (F : I → I → I → I → ℝ≥0∞) :
    ∑ c, A c*∑ x, Φ x*∑ y, (∑ p ∈ C, Ψ p y)*∑ d, B d*F c x y d = ∑ p ∈ C, ∑ c, A c*∑ x, Φ x*∑ y, Ψ p y*∑ d, B d*F c x y d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => Finset.sum_mul ..)

theorem read_cells (N : Medium) {T : Type*} (A : Finset T) {χ ω : T → Space → ℝ} (hχ : ∀ p x, 0 ≤ χ p x) (hω : ∀ p x, 0 ≤ ω p x)
    (h : ∀ x, ∑ p ∈ A, χ p x = φ x) (h' : ∀ x, ∑ p ∈ A, ω p x = ψ x) :
    N.read (N.spot κ) [φ,ψ] f = ∑ p ∈ A, ∑ p' ∈ A, N.read (N.spot κ) [χ p,ω p'] f := by
  simp only [read_quad,quad,mark_sum N A hχ h,mark_sum N A hω h']
  rw [quad_first]
  exact Finset.sum_congr rfl fun p _ => quad_second ..

theorem ring_cells (N : Medium) {T : Type*} (A : Finset T) {χ ω : T → Space → ℝ} (hχ : ∀ p x, 0 ≤ χ p x) (hω : ∀ p x, 0 ≤ ω p x)
    (h : ∀ x, ∑ p ∈ A, χ p x = φ x) (h' : ∀ x, ∑ p ∈ A, ω p x = ψ x) :
    ringOf N φ ψ = ∑ p ∈ A, ∑ p' ∈ A, ringOf N (χ p) (ω p') := by
  have h₁ (ψ : Space → ℝ) : ringOf N φ ψ = ∑ p ∈ A, ringOf N (χ p) ψ := by
    simp only [ringOf,mark_sum N A hχ h,Finset.sum_mul]
    exact Finset.sum_comm
  have h₂ (φ : Space → ℝ) : ringOf N φ ψ = ∑ p ∈ A, ringOf N φ (ω p) := by
    simp only [ringOf,mark_sum N A hω h',Finset.sum_mul]
    have e (x : N.I) : ∑ y, ∑ p ∈ A, N.mark (ω p) y*ENNReal.ofReal (Bridge.Sector.residual N.graph 1 (Bridge.Occupation.double y) (Bridge.Occupation.double x)) =
      ∑ p ∈ A, ∑ y, N.mark (ω p) y*ENNReal.ofReal (Bridge.Sector.residual N.graph 1 (Bridge.Occupation.double y) (Bridge.Occupation.double x)) := Finset.sum_comm
    simp only [e,Finset.mul_sum (s := A)]
    exact Finset.sum_comm
  rw [h₁]
  exact Finset.sum_congr rfl fun p _ => h₂ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
