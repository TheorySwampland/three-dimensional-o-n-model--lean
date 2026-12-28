module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Finite
public import UniqueCFT.Analysis.Rigidity.Gradient.Coordinates
public import UniqueCFT.Analysis.Rigidity.Gradient.Separating

/-! A uniform finite order suffices for transverse tests. The centers of
the tests may be nonclosed points of the formal spectrum. Coefficient
sections adapted to each center ensure the formal chain rule there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open IsLocalRing UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc

variable {ι : Type} [Fintype ι]

/-- Parameter differentiation with a single velocity for all series. -/
def ChainRule {K : Type} [Field K] :
    (n : ℕ) → (MvPowerSeries ι ℂ →+* Jet K n) → Prop
  | 0, _ => True
  | n+1, φ => ∃ v, ∀ p, Gradient.Formula (n := n) φ v p

variable (F : ι → MvPowerSeries ι ℂ)

/-- Equations vanishing through a given order in every transverse jet
obtained by reducing a map to a discrete valuation ring. -/
def test (n : ℕ) : Ideal (MvPowerSeries ι ℂ) where
  carrier := {x | ∀ (B : Type) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (K : Type) [Field K] [CharZero K] (u : MvPowerSeries ι ℂ →+* B) (φ : B →+* Jet K n),
    ChainRule n (φ.comp u) → (∀ i, φ (u (F i)) = 0) → φ (u x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy B _ _ _ K _ _ u φ hc hf
    rw [map_add,map_add,hx B K u φ hc hf,hy B K u φ hc hf,zero_add]
  smul_mem' := by
    intro a x hx B _ _ _ K _ _ u φ hc hf
    rw [smul_eq_mul,map_mul,map_mul,hx B K u φ hc hf,mul_zero]

theorem forceIdeal_le_test (n : ℕ) : forceIdeal F ≤ test F n := by
  intro x hx B b hB hD K k hk u φ _ hf
  have he : Ideal.map u (Ideal.span (Set.range F)) ≤ RingHom.ker φ := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hf i
  exact he (map_mem_of_dependent u (mem_forceIdeal.mp hx))

private theorem unit_case {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [CharZero (ResidueField B)] {u : MvPowerSeries ι ℂ →+* B} {x : MvPowerSeries ι ℂ}
    (hs : Smaller (u ∘ F) (u x)) (hu : IsUnit (u x)) :
    ∃ n : ℕ, ∃ φ : B →+* Jet (ResidueField B) n,
      ChainRule n (φ.comp u) ∧ (∀ i, φ (u (F i)) = 0) ∧ φ (u x) ≠ 0 := by
  let φ := (algebraMap (ResidueField B) (Jet (ResidueField B) 0)).comp (residue B)
  refine ⟨0,φ,trivial,?_,(hu.map φ).ne_zero⟩
  intro i
  obtain ⟨y,hy,he⟩ := hs i
  change φ ((u ∘ F) i) = 0
  rw [he,map_mul]
  have hz : φ y = 0 := by
    rw [show φ y = algebraMap _ _ (residue B y) from rfl,(residue_eq_zero_iff _).mpr hy,map_zero]
  rw [hz,mul_zero]

private theorem separating_test {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [CharZero (ResidueField B)] {u : MvPowerSeries ι ℂ →+* B} {x : MvPowerSeries ι ℂ}
    (hs : Smaller (u ∘ F) (u x)) (hx : u x ≠ 0) :
    ∃ n : ℕ, ∃ φ : B →+* Jet (ResidueField B) n,
      ChainRule n (φ.comp u) ∧ (∀ i, φ (u (F i)) = 0) ∧ φ (u x) ≠ 0 := by
  by_cases hu : IsUnit (u x)
  · exact unit_case F hs hu
  obtain ⟨A,hA⟩ := Gradient.exists_adapted ((residue B).comp u)
  have ha : Set.InjOn (residue B) (A.map u) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
    exact congrArg u (hA.faithful hp hq he)
  obtain ⟨n,φ,hne,hz,hc,hconst⟩ := Gradient.separating_jet (A.map u) ha (u x) hx hu
  refine ⟨n+1,φ,hA.test n (φ.comp u) (fun p => hc _)
    (fun p hp => hconst _ ⟨p,hp,rfl⟩),?_,hne⟩
  intro i
  obtain ⟨y,hy,he⟩ := hs i
  change φ ((u ∘ F) i) = 0
  rw [he,map_mul,mul_comm]
  exact Jet.project_killed ((hc _).trans ((residue_eq_zero_iff _).mpr hy)) hz

theorem test_at_prime (x : MvPowerSeries ι ℂ) (hp : ((forceIdeal F).colon {x}).IsPrime) :
    ∃ n : ℕ, ∀ a, a*x ∈ test F n → a*x ∈ forceIdeal F := by
  have : IsDomain (MvPowerSeries ι ℂ) := NoZeroDivisors.to_isDomain _
  have hx : x ≠ 0 := by
    rintro rfl
    exact hp.ne_top Submodule.colon_singleton_zero
  have ha (s : MvPowerSeries ι ℂ) (h : Dependent F (s*x)) : s ∈ (forceIdeal F).colon {x} :=
    Submodule.mem_colon_singleton.mpr (mem_forceIdeal.mpr h)
  obtain ⟨B,b,hB,hD,u,hu,hs,hF⟩ := separating_curve hp hx ha
  let g := (residue B).comp (u.comp (algebraMap ℂ (MvPowerSeries ι ℂ)))
  have : CharZero (ResidueField B) := charZero_of_injective_ringHom g.injective
  obtain ⟨n,φ,hc,hz,hne⟩ := separating_test F hF hu
  refine ⟨n,?_⟩
  intro a h
  by_contra hn
  have hv := (hs a (fun e => hn (Submodule.mem_colon_singleton.mp e))).map φ
  have he := h B (ResidueField B) u φ hc hz
  rw [map_mul,map_mul] at he
  exact hne (hv.mul_left_cancel (he.trans (mul_zero _).symm))

/-- All lower-order tests are retained. A jet solving the equations
through order n need not continue to solve them through order n+1. -/
def through (n : ℕ) : Ideal (MvPowerSeries ι ℂ) := ⨅ j ≤ n, test F j

theorem finite_order : ∃ N : ℕ, ∀ n ≥ N, through F n = forceIdeal F := by
  obtain ⟨s,hs⟩ := finite_of_prime_colon (forceIdeal_le_test F) (test_at_prime F)
  refine ⟨s.sup id,fun n hn => le_antisymm ?_ (le_iInf fun j => le_iInf fun _ =>
    forceIdeal_le_test F j)⟩
  intro x hx
  refine hs x fun j hj => ?_
  simp only [through,Ideal.mem_iInf] at hx
  exact hx j ((Finset.le_sup (f := id) hj).trans hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
