module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Registration

/-! Transfer real exchange identities to the pressure board.
A fixed exterior and a retained graph can both be present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure.Fusion
open scoped Classical

variable {I σ τ R T : Type} [CommRing R] [Algebra ℝ R] [CommRing T] [Algebra ℝ T]
    {z : σ → R} {w : τ → T} {L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ}
    {φ : R →ₗ[ℝ] ℝ} {ψ : R →ₗ[ℝ] T →ₗ[ℝ] ℝ}
    {K : Multiset σ → Multiset τ → ℂ}

def Reads (z : σ → R) (L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (φ : R →ₗ[ℝ] ℝ) : Prop :=
  ∀ {x u}, Interpret z x u → L x = (φ u : ℂ)

theorem joint_left (hk : ∀ m n, K m n = (ψ (m.map z).prod (n.map w).prod : ℂ))
    {y : MvPolynomial τ ℂ} {v : T} (hy : Interpret w y v) :
    Reads z ((joint K).flip y) (ψ.flip v) :=
  fun {_ _} h => h.pair hy ψ hk

theorem joint_right (hk : ∀ m n, K m n = (ψ (m.map z).prod (n.map w).prod : ℂ))
    {x : MvPolynomial σ ℂ} {u : R} (hx : Interpret z x u) :
    Reads w (joint K x) (ψ u) :=
  fun {_ _} h => hx.pair h ψ hk

theorem Reads.mul (hl : Reads z L φ) {x : MvPolynomial σ ℂ} {u : R} (hx : Interpret z x u) :
    Reads z (L.comp (LinearMap.mul ℂ _ x)) (φ.comp (LinearMap.mul ℝ _ u)) :=
  fun {_ _} h => hl (hx.mul h)

def Exchanges (G : Gas I) (S : Finset I) (A B : I → R) (φ : R →ₗ[ℝ] ℝ) : Prop :=
  ∀ i ∈ S, ∀ u v : Finset I, insert i (u ∪ v) ∈ G.families S →
    i ∉ u ∪ v → Disjoint u v →
    φ (A i * ((∏ j ∈ u, A j) * ∏ j ∈ v, B j)) =
      φ (B i * ((∏ j ∈ u, A j) * ∏ j ∈ v, B j))

theorem exchange {G : Gas I} {S : Finset I} {f g : I → MvPolynomial σ ℂ}
    {A B : I → R} (hl : Reads z L φ)
    (hf : ∀ i ∈ S, Interpret z (f i) (A i)) (hg : ∀ i ∈ S, Interpret z (g i) (B i))
    (he : Exchanges G S A B φ) : Exchange G S f g L := by
  intro i hi u v hv hu hd
  have hs : u ∪ v ⊆ S := (insert_subset_iff.mp (G.mem_families.mp hv).1).2
  have hp := (prod (s := u) (fun j hj => hf j (hs (mem_union_left _ hj)))).mul
    (prod (s := v) (fun j hj => hg j (hs (mem_union_right _ hj))))
  rw [hl ((hf i hi).mul hp),hl ((hg i hi).mul hp),he i hi u v hv hu hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
