module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Theory.Symmetry.WardIdentity

/-! Local Ward identities for real bosonic correlators. The negative
outward flux acts on the insertions inside the sphere. The response
can include derivatives in position as well as a change of field label. -/

@[expose] public section
noncomputable section
namespace QFTInfra.Theory.Symmetry

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction MeasureTheory

variable {d : ℕ} {I A : Type*}

/-- The flux density at position u, contracted with its outward unit
normal. The other insertions are held fixed. -/
abbrev Flux (d : ℕ) (I : Type*) : Type _ :=
  ∀ n, (Fin n → I) → Config d n → Point d → Point d → ℝ

/-- Infinitesimal change of one insertion in a fixed mixed correlator. -/
abbrev Response (d : ℕ) (I : Type*) : Type _ :=
  ∀ n, (Fin n → I) → Config d n → Fin n → ℝ

/-- The Euclidean sphere integral is computed by radial projection of
volume, with the same sign and normalization as the stress Ward identity. -/
def HasWardFlux (flux : Flux d I) (δ : Response d I) : Prop :=
  ∀ (n : ℕ) (l : Fin n → I) (x : Config d n), Function.Injective x →
    ∀ (c : Point d) (r : ℝ), 0 < r → (∀ i, radius (x i - c) ≠ r) →
      let ball := {y : Point d | radius y < r}
      let density := fun y : Point d =>
        let N := (radius y)⁻¹ • y
        flux n l x (c + r • N) N
      IntegrableOn density ball volume ∧
        -(((d : ℝ) + 1) / r) * (∫ y in ball, density y) =
          ∑ i, if radius (x i - c) < r then δ n l x i else 0

/-- For each infinitesimal internal rotation, the current implements
its action on every enclosed label. A field invariant under the
rotation has the zero insertion as its variation. -/
def HasInternalWardIdentity (G : SeparatedKernel d I ℝ)
    (current : A → Fin (d + 1) → I) (variation : A → I → I) : Prop :=
  ∀ a : A, HasWardFlux (d := d) (I := I)
    (fun n l x y N =>
      ∑ i, N i * G (n + 1) (Fin.cons (current a i) l) (Fin.cons y x))
    (fun n l x i => G n (Function.update l i (variation a (l i))) x)

end QFTInfra.Theory.Symmetry
end
