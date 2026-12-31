module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Bond
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action
import Mathlib.Tactic.Ring

/-! Each internal lattice edge has its own periodic edge, by injectivity
on its starting point. Pair the mark with precisely that factor and keep
the original coupling on every remaining edge of the periodic graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

open FixedCenter.Large renaming target → endSite
open FixedCenter.Large.Sign (flip_hidden)
open FixedCenter.Large.Sign renaming flip → transform
open ShortArm.Flag (bonds axis Bond)

variable {I : Type} [AddCommGroup I] {N : ℕ+} {a : Fin N}
  {Λ : Finset Site} {β : ℝ} {p : Site →+ I} {σ : I → Spin N}

def mapBond (p : Site →+ I) (e : Bond) : I × Fin 3 := (p e.1,e.2)

theorem injective (hi : Set.InjOn p (Λ : Set Site)) :
    Set.InjOn (mapBond p) (bonds Λ : Set Bond) := by
  intro e he f hf h
  exact Prod.ext (hi (Flag.mem_bonds.mp he).1 (Flag.mem_bonds.mp hf).1
    (congrArg Prod.fst h)) (congrArg (Prod.snd (α := I)) h)

theorem endpoint (p : Site →+ I) (e : Bond) :
    endSite p (mapBond p e) = p (ExternalField.Decay.target e) := by
  rw [ExternalField.Decay.target,map_add]
  rfl

def edge (β : ℝ) (p : Site →+ I) (a : Fin N) (σ : I → Spin N) (e : I × Fin 3) : ℝ :=
  Real.exp (β * ((σ e.1).val a * (σ (endSite p e)).val a))

variable [Fintype I] [DecidableEq I]

private theorem residual (hβ : 0 ≤ β) (p : Site →+ I) (hs : ∀ i, 0 ≤ (σ i).val a)
    (e : I × Fin 3) : Positive (fun s => edge β p a (transform a s σ) e) := by
  simp only [edge,flip_hidden]
  exact ((Positive.const hβ).mul (((Positive.single _).mul (Positive.const (hs _))).mul
    ((Positive.single _).mul (Positive.const (hs _))))).exp

private theorem marked (hβ : 0 ≤ β) (p : Site →+ I) (hs : ∀ i, 0 ≤ (σ i).val a)
    (A : Finset Bond) {e : Bond} (he : e ∈ bonds Λ) :
    Positive (fun s =>
      let q := Flag.prob β (axis a (transform a s σ ∘ (fun i : ↥Λ => p i.val))) e
      edge β p a (transform a s σ) (mapBond p e) * (if e ∈ A then q else 1-q)) := by
  obtain ⟨hx,hy⟩ := Flag.mem_bonds.mp he
  simp only [Flag.prob,Flag.axis_of_mem a _ hx,Flag.axis_of_mem a _ hy,Function.comp_apply,
    edge,endpoint,flip_hidden]
  exact Positive.bond hβ (hs (p e.1)) (hs (p (ExternalField.Decay.target e))) (p e.1) (p (ExternalField.Decay.target e)) (e ∈ A)

theorem periodic (hβ : 0 ≤ β) (hi : Set.InjOn p (Λ : Set Site))
    (hs : ∀ i, 0 ≤ (σ i).val a) (A : Finset Bond) :
    Positive (fun s =>
      (∏ e, edge β p a (transform a s σ) e) *
        Flag.weight β (bonds Λ) (axis a (transform a s σ ∘ (fun i : ↥Λ => p i.val))) A) := by
  let Z := (bonds Λ).image (mapBond p)
  have he (s : I → ℤˣ) : (∏ e, edge β p a (transform a s σ) e) =
      (∏ e ∈ Finset.univ \ Z, edge β p a (transform a s σ) e) *
        ∏ e ∈ bonds Λ, edge β p a (transform a s σ) (mapBond p e) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ Z), Finset.prod_image (injective hi)]
  simp_rw [he,Flag.weight,mul_assoc (∏ e ∈ Finset.univ \ Z, _), ← Finset.prod_mul_distrib]
  exact (Positive.prod _ (fun e _ => residual hβ p hs e)).mul
    (Positive.prod _ (fun _ h => marked hβ p hs A h))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact
end
