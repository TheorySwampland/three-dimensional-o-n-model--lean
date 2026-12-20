module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.TangentGap

/-! The opposite-charge inequality for an arbitrary finite easy-plane
graph with longitudinal field and independent log-concave radial weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory
open scoped ComplexConjugate

structure EasyPlane (V E : Type) where
  left : E → V
  right : E → V
  planar : E → ℝ
  axial : E → ℝ
  field : V → ℝ
  easy : ∀ e, |axial e| ≤ planar e

variable {V E : Type}

@[simp] theorem axis_spinTurn (a : Circle) (z : Rotor) : axis (spinTurn a z) = axis z := rfl

@[simp] theorem complexSpin_spinTurn (a : Circle) (z : Rotor) :
    complexSpin (spinTurn a z) = (a : ℂ) * complexSpin z := by
  simp only [complexSpin,spinTurn,Circle.coe_mul]
  ring

@[simp] theorem bondEnergy_spinTurn (A B : ℝ) (a : Circle) (u v : Rotor) :
    bondEnergy A B (spinTurn a u) (spinTurn a v) = bondEnergy A B u v := by
  rw [bondEnergy,bondEnergy,axis_spinTurn,axis_spinTurn,complexSpin_spinTurn,complexSpin_spinTurn,
    map_mul,mul_mul_mul_comm (a : ℂ),Complex.mul_conj',Circle.norm_coe]
  simp

namespace EasyPlane

variable (G : EasyPlane V E)

def terms (p q : V → ℝ) : E ⊕ V ⊕ V ⊕ V → Term V
  | .inl e => .edge (G.left e) (G.right e) (G.planar e) (G.axial e)
  | .inr (.inl v) => .field v (G.field v)
  | .inr (.inr (.inl v)) => .plus v (p v)
  | .inr (.inr (.inr v)) => .minus v (q v)

theorem admissible {p q : V → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ k, (G.terms p q k).Admissible := by
  rintro (e|v|v|v)
  · exact G.easy e
  · exact trivial
  · exact hp v
  · exact hq v

variable [Fintype V]

def planeSource (p : V → ℝ) (ω : V → Rotor) : ℂ :=
  ∑ i, (p i : ℂ) * complexSpin (ω i)

theorem continuous_planeSource (p : V → ℝ) : Continuous (planeSource p) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_complexSpin.comp (continuous_apply i))

theorem planeSource_turn (p : V → ℝ) (a : Circle) (ω : V → Rotor) :
    planeSource p (turnAll a ω) = (a : ℂ) * planeSource p ω := by
  simp only [planeSource,turnAll,complexSpin_spinTurn,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype E]

def energy (ω : V → Rotor) : ℝ :=
  (∑ e, bondEnergy (G.planar e) (G.axial e) (ω (G.left e)) (ω (G.right e))) +
    ∑ v, G.field v * axis (ω v)

def weight (ω : V → Rotor) := Real.exp (G.energy ω)

theorem continuous_energy : Continuous G.energy := by
  have h (i : V) := continuous_complexSpin.comp (continuous_apply (A := fun _ : V => Rotor) i)
  have a (i : V) := continuous_axis.comp (continuous_apply (A := fun _ : V => Rotor) i)
  simp only [Function.comp_def] at h a
  unfold energy bondEnergy
  fun_prop

theorem continuous_weight : Continuous G.weight := G.continuous_energy.rexp

theorem weight_turn (a : Circle) (ω : V → Rotor) : G.weight (turnAll a ω) = G.weight ω := by
  simp only [weight,energy,turnAll,bondEnergy_spinTurn,axis_spinTurn]

theorem rotating (w : V → Profile) (p q : V → ℝ) :
    Rotating (productLaw w) turnAll G.weight (planeSource p) (planeSource q) :=
  ⟨turnAll_preserving w,G.continuous_weight,continuous_planeSource _,continuous_planeSource _,
    G.weight_turn,planeSource_turn p,planeSource_turn q⟩

theorem exp_terms (p q : V → ℝ) (t : ℝ) (ω : V → Rotor) :
    Complex.exp (∑ k, Term.reading t ω (G.terms p q k)) =
      (G.weight ω : ℂ) * Complex.exp ((t : ℂ) * planeSource p ω + conj (planeSource q ω)) := by
  rw [weight,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  simp only [Fintype.sum_sum_type,terms,Term.reading,energy,planeSource,Complex.ofReal_add,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,map_sum,map_mul,Complex.conj_ofReal,
    add_assoc,mul_assoc]

variable (w : V → Profile) {p q : V → ℝ}

theorem ray (hp : 0 ≤ p) (hq : 0 ≤ q) :
    RayBound (tilt (productLaw w) G.weight (planeSource p) (planeSource q)) := by
  have h := Term.ray_exp (G.terms p q) w (G.admissible hp hq)
  simp_rw [G.exp_terms] at h
  exact h

theorem partition_pos : 0 < ∫ ω, G.weight ω ∂productLaw w :=
  integral_weight_pos w G.continuous_weight (fun _ => Real.exp_pos _)

theorem pair_bound (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∫ ω, (Complex.exp (planeSource p ω + conj (planeSource q ω))).re * G.weight ω ∂productLaw w) /
      (∫ ω, G.weight ω ∂productLaw w) ≤
    Real.exp ((∫ ω, (planeSource p ω * conj (planeSource q ω)).re * G.weight ω ∂productLaw w) /
      ∫ ω, G.weight ω ∂productLaw w) := by
  rw [← (G.rotating w p q).eval_one]
  exact (G.rotating w p q).estimate (G.ray w hp hq) (G.partition_pos w)

theorem no_gap (hp : 0 ≤ p) (hq : 0 ≤ q) (d : ℝ)
    (h₁ : 0 < ∫ ω, expGap (planeSource p) (planeSource q) d ω * G.weight ω ∂productLaw w)
    (h₂ : 0 < ∫ ω, pairGap (planeSource p) (planeSource q) d ω * G.weight ω ∂productLaw w) : False :=
  (G.rotating w p q).no_gap (G.ray w hp hq) (G.partition_pos w) d h₁ h₂

end EasyPlane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
