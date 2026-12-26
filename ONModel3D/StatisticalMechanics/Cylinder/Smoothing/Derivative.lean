module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! On a finite-dimensional space of continuous functions, every
second derivative along a fixed curve is bounded on its domain.
The bound only uses the function space and the curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

def Second (f : ℝ → ℂ) (a : ℂ) : Prop :=
  ∃ g : ℝ → ℂ, (∀ t, HasDerivAt f (g t) t) ∧ HasDerivAt g a 0

variable {f g : ℝ → ℂ} {a b : ℂ}

theorem Second.unique (hf : Second f a) (hg : Second f b) : a = b := by
  obtain ⟨u,hu,ha⟩ := hf
  obtain ⟨v,hv,hb⟩ := hg
  have he : u = v := funext fun t => (hu t).unique (hv t)
  subst v
  exact ha.unique hb

theorem Second.zero : Second (fun _ => 0) 0 :=
  ⟨fun _ => 0,fun _ => hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem Second.add (hf : Second f a) (hg : Second g b) :
    Second (fun t => f t + g t) (a+b) := by
  obtain ⟨u,hu,ha⟩ := hf
  obtain ⟨v,hv,hb⟩ := hg
  exact ⟨fun t => u t + v t,fun t => (hu t).add (hv t),ha.add hb⟩

theorem Second.smul (c : ℂ) (hf : Second f a) : Second (fun t => c • f t) (c • a) := by
  obtain ⟨u,hu,ha⟩ := hf
  exact ⟨fun t => c • u t, fun t => (hu t).const_smul c, ha.const_smul c⟩

variable {X : Type*} [TopologicalSpace X] (V : Submodule ℂ C(X, ℂ)) (γ : ℝ → X)

def domain : Submodule ℂ C(X, ℂ) where
  carrier := {u | u ∈ V ∧ ∃ z, Second (fun t => u (γ t)) z}
  zero_mem' := ⟨V.zero_mem, 0, Second.zero⟩
  add_mem' := by
    rintro u v ⟨hu,a,ha⟩ ⟨hv,b,hb⟩
    exact ⟨V.add_mem hu hv, a+b, ha.add hb⟩
  smul_mem' := by
    rintro c u ⟨hu,a,ha⟩
    exact ⟨V.smul_mem c hu, c • a, ha.smul c⟩

theorem second_exists (u : domain V γ) : ∃ z, Second (fun t => u.val (γ t)) z :=
  u.property.2

def derivative : domain V γ →ₗ[ℂ] ℂ where
  toFun u := (second_exists V γ u).choose
  map_add' u v := Second.unique (second_exists V γ (u+v)).choose_spec
    ((second_exists V γ u).choose_spec.add (second_exists V γ v).choose_spec)
  map_smul' c u := Second.unique (second_exists V γ (c • u)).choose_spec
    ((second_exists V γ u).choose_spec.smul c)

instance finite_domain [Module.Finite ℂ V] : Module.Finite ℂ (domain V γ) :=
  Submodule.finiteDimensional_of_le (show domain V γ ≤ V from fun _ h => h.1)

variable [CompactSpace X] [Module.Finite ℂ V]

def derivativeCLM : domain V γ →L[ℂ] ℂ :=
  ⟨derivative V γ, (derivative V γ).continuous_of_finiteDimensional⟩

def bound := ‖derivativeCLM V γ‖

theorem bound_nonneg : 0 ≤ bound V γ := norm_nonneg (derivativeCLM V γ)

theorem second_le {u : C(X, ℂ)} (hu : u ∈ V) (ha : Second (fun t => u (γ t)) a) :
    ‖a‖ ≤ bound V γ * ‖u‖ := by
  let v : domain V γ := ⟨u, hu, a, ha⟩
  have he : derivative V γ v = a := Second.unique (second_exists V γ v).choose_spec ha
  rw [← he]
  exact (derivativeCLM V γ).le_opNorm v

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end
