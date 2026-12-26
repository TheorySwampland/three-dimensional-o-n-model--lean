module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Ward

/-! Three freely permutable coordinates and a form taking one reading from
each. Permuting an axis and its entire list of sites preserves a reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open MeasureTheory LeeYang MvPolynomial
open FixedCenter.Large.Projection
open ExternalField.Decay (graphAction)
open Stiffness.Slab (relabel relabel_apply relabel_preserving)

/-- A ferromagnetic graph with three distinguished free axes. -/
structure Triple (N : ℕ+) (V E : Type) where
  u : E → V
  v : E → V
  J : E → ℝ
  w : V → Fin N → ℝ
  j : Fin N
  k : Fin N
  l : Fin N
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  hj : ∀ x, w x j = 0
  hk : ∀ x, w x k = 0
  hl : ∀ x, w x l = 0
  ferro : ∀ e, 0 ≤ J e
  nonneg : 0 ≤ w

variable {N : ℕ+} {V E : Type}

/-- A family of polynomial readings indexed by the chosen coordinate. -/
abbrev Reading (V : Type) (N : ℕ+) := Fin N → Poly V N

def Equivariant (A : Reading V N) : Prop := ∀ (π : Equiv.Perm (Fin N)) c (σ : V → Spin N),
  ev (A c) (fun x => relabel π (σ x)) = ev (A (π c)) σ

theorem Equivariant.add {A B : Reading V N} (hA : Equivariant A) (hB : Equivariant B) :
    Equivariant (A + B) := by
  intro π c σ
  simp only [Pi.add_apply, ev_add, hA π c σ, hB π c σ]

theorem Equivariant.neg {A : Reading V N} (hA : Equivariant A) : Equivariant (-A) := by
  intro π c σ
  simp only [Pi.neg_apply, ev_neg, hA π c σ]

theorem Equivariant.scale {A : Reading V N} (hA : Equivariant A) (r : ℝ) :
    Equivariant (fun i => C r * A i) := by
  intro π c σ
  simp only [ev_mul, ev_C, hA π c σ]

variable [Fintype V] [Fintype E]

def square (P : V → ℝ) : Reading V N := fun c => leg c P ^ 2

def couple (P Q : V → ℝ) : Reading V N := fun c => leg c P * leg c Q

theorem square_equivariant (P : V → ℝ) : Equivariant (N := N) (square P) := by
  intro π c σ
  simp only [square, ev_pow, ev_leg, projection, relabel_apply]

theorem couple_equivariant (P Q : V → ℝ) : Equivariant (N := N) (couple P Q) := by
  intro π c σ
  simp only [couple, ev_mul, ev_leg, projection, relabel_apply]

namespace Triple

variable (G : Triple N V E) {a b : Fin N} {A B D : Reading V N}

abbrev avg := expect G.u G.v G.J G.w

/-- Swap two free axes in any polynomial reading. -/
theorem swap (ha : ∀ x, G.w x a = 0) (hb : ∀ x, G.w x b = 0)
    {p q : Poly V N}
    (he : ∀ σ, ev p (fun x => relabel (Equiv.swap a b) (σ x)) = ev q σ) :
    G.avg p = G.avg q := by
  let π := Equiv.swap a b
  let T : (V → Spin N) ≃ₜ (V → Spin N) := Homeomorph.piCongrRight fun _ => relabel π
  have hT : MeasurePreserving T (prior V N) (prior V N) :=
    measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => relabel π) fun _ => relabel_preserving π
  let H := graphAction G.u G.v G.J G.w 0
  have hH (σ : V → Spin N) : H (T σ) = H σ := by
    have h1 (x : V) (c : Fin N) : G.w x c * (T σ x).val c = G.w x c * (σ x).val c := by
      change G.w x c * (relabel π (σ x)).val c = _
      rw [relabel_apply]
      by_cases hc : c = a
      · rw [hc, ha, zero_mul, zero_mul]
      by_cases hd : c = b
      · rw [hd, hb, zero_mul, zero_mul]
      rw [show π c = c from Equiv.swap_apply_of_ne_of_ne hc hd]
    have h2 (x y : V) : inner ℝ (T σ x).val (T σ y).val = inner ℝ (σ x).val (σ y).val :=
      LinearIsometryEquiv.inner_map_map _ _ _
    simp only [H, graphAction, LayerBridge.Capacity.exchange, h1, h2, Pi.zero_apply, zero_mul]
  rw [avg, expect_apply, expect_apply, mean, mean]
  refine congrArg (· / _) ((hT.integral_comp T.measurableEmbedding _).symm.trans ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change ev p (T σ) * Real.exp (H (T σ)) = ev q σ * Real.exp (H σ)
  rw [hH, show ev p (T σ) = ev q σ from he σ]

/-- A trilinear form using one reading of each free color. -/
def form (A B D : Reading V N) := G.avg (A G.j * B G.k * D G.l)

theorem swap_left (hA : Equivariant A) (hB : Equivariant B) (hD : Equivariant D) :
    G.form A B D = G.form B A D := by
  refine G.swap G.hj G.hk fun σ => ?_
  simp only [ev_mul, hA (Equiv.swap G.j G.k), hB (Equiv.swap G.j G.k), hD (Equiv.swap G.j G.k),
    Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne G.jl.symm G.kl.symm]
  ring

theorem swap_right (hA : Equivariant A) (hB : Equivariant B) (hD : Equivariant D) :
    G.form A B D = G.form A D B := by
  refine G.swap G.hk G.hl fun σ => ?_
  simp only [ev_mul, hA (Equiv.swap G.k G.l), hB (Equiv.swap G.k G.l), hD (Equiv.swap G.k G.l),
    Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne G.jk G.jl]
  ring

end Triple

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
