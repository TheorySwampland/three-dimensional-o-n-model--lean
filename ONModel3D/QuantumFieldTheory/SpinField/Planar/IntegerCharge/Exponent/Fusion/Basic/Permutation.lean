module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Meet

/-! Permuting a fused insertion also permutes its displacement.
The weighted spin reading is unchanged before taking limits. With
no fused insertions the reading is constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open Critical.Interaction (radius)

variable {A : Spin} {α : ℝ} {K : Kernel} {n m : ℕ}

private theorem tags_perm (p : Fin n → Sign) (x : Config 2 n) (π : Equiv.Perm (Fin n)) :
    tags (p ∘ π) (x ∘ π) = tags p x :=
  Equiv.sum_comp π fun i => mark (p i) (x i)

private theorem shrinking_perm (τ : Equiv.Perm (Fin m)) :
    Tendsto (fun h : Config 2 m => h ∘ τ) (shrinking m) (shrinking m) := by
  have h := shrinking_iff.mp (tendsto_id (x := shrinking m))
  exact shrinking_iff.mpr ⟨fun j => h.1 (τ j), h.2.mono fun _ hp j => hp (τ j)⟩

theorem permutation (hl : PairLimit A α K) :
    ∀ w : Word, w.Separated → ∀ π : Equiv.Perm (Fin w.n), ∀ τ : Equiv.Perm (Fin w.m),
      K ⟨w.n, w.m, w.p ∘ π, w.q ∘ τ, w.x ∘ π, w.y ∘ τ⟩ = K w := by
  intro w hw π τ
  let v : Word := ⟨w.n, w.m, w.p ∘ π, w.q ∘ τ, w.x ∘ π, w.y ∘ τ⟩
  obtain ⟨hx,hy,hd⟩ := Fin.append_injective_iff.mp hw
  have hv : v.Separated := Fin.append_injective_iff.mpr
    ⟨hx.comp π.injective, hy.comp τ.injective, fun i j => hd (π i) (τ j)⟩
  refine tendsto_nhds_unique (((hl v hv).comp (shrinking_perm τ)).congr fun h => ?_) (hl w hw)
  have ht : emit v (h ∘ τ) = emit w h := by
    change tags (w.p ∘ π) (w.x ∘ π) + tags (w.q ∘ τ) (w.y ∘ τ) +
      tags (w.q ∘ τ) ((w.y + h) ∘ τ) = _
    rw [tags_perm, tags_perm, tags_perm]
    rfl
  have he : weight α (h ∘ τ) = weight α h :=
    Equiv.prod_comp τ fun j => radius (h j) ^ (-α)
  change read A α v (h ∘ τ) = read A α w h
  rw [read,read,ht,he]

theorem spin_identity (hl : PairLimit A α K) (p : Fin n → Sign) (x : Config 2 n)
    (hx : Function.Injective x) : K (spinWord p x) = A (tags p x) := by
  refine tendsto_nhds_unique (hl _ (separated_spin (p := p) hx)) ?_
  refine tendsto_const_nhds.congr fun h => ?_
  change Config 2 0 at h
  change A (tags p x) = (weight (m := 0) α h : ℂ) *
    A (tags p x + tags (n := 0) Fin.elim0 Fin.elim0 + tags (n := 0) Fin.elim0 ((Fin.elim0 : Config 2 0) + h))
  simp only [weight, tags, Fin.prod_univ_zero, Fin.sum_univ_zero, add_zero,
    Complex.ofReal_one, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
