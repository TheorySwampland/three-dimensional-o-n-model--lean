module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion

/-! Obtain the single-copy tables directly from separated
one-bond limits. The unmarked and normalized magnetic entries
are evaluations in the heated law, including for the reversed
orientation of the outer word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress (position)
open Reheat (profile kernel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {n : ℕ}

theorem observed_div (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (i m : ℕ)
    (A X : Charge Site) (e : LatticeBond) :
    Layer.observed h i m (X/A) e = Layer.observed h i m (A/X) e := by
  have hi : Heat.cosine (X/A) = Heat.cosine (A/X) := by
    rw [← inv_div A X]
    ext σ
    let y := fun k => point (σ k)
    change XY.re (((A/X) y)⁻¹) = XY.re ((A/X) y)
    rw [XY.re,XY.re,Circle.coe_inv_eq_conj,Complex.conj_re]
  simp only [Layer.observed,hi]

def table (E : SingleBond) (P : FieldLaw 2) (s : Fin n → Bool)
    (y : Config 2 (n+2)) (v : Point 2) : Layer :=
  Layer.magnetic P s y (E n s (Sign.tail y) v 0)
    (E (n+2) (Sign.append true s) y v 0) (E (n+2) (Sign.append false s) y v 0)

theorem layer (he : Insertion h E) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t)
    (hzero : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P))
    {I : Type} {l : Filter I} [l.IsCountablyGenerated] {k : I → ℕ}
    (hk : Tendsto k l atTop) (s : Fin n → Bool)
    {y : Config 2 (n+2)} {v : Point 2} {x : I → Fin (n+2) → Site} {z : I → Site}
    (hy : Function.Injective y) (hv : ∀ i, v ≠ y i)
    (hx : Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) ∘ x i) l (𝓝 y))
    (hz : Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) (z i)) l (𝓝 v))
    (j : Fin 3) :
    let A := fun i => Kernel.word (x i 0,x i 1)
    let X := fun i => Sign.charge s (Sign.tail (x i))
    let w := fun i => Quadrature.row ν t (u (k i))
    let r := fun i => Layer.edge (z i,j)
    Layer.Limit (fun i => Layer.lattice (w i) (A i) (r i) (w i (r i))
      (Unit.p ν (u (k i)))⁻¹ (Layer.multiplier h (k i) ^ n) (X i))
      l (table E P s y v) := by
  have hne := sub_ne_zero.mpr (Sign.head_ne hy)
  have hpos : kernel P (y 0 - y 1) ≠ 0 := by
    rw [Reheat.kernel_radial hν hS hp h hT ht hzero _ hne]
    exact (hg.positive _ (radius_pos hne)).ne'
  have h₁ := he.fixed (Sign.append true s) hy hv hk hx hz j
  have h₂ := he.fixed (Sign.append false s) hy hv hk hx hz j
  have hx' : Tendsto (fun i => position (reciprocal (u (k i)) (h.pos (k i))) ∘
      Sign.tail (x i)) l (𝓝 (Sign.tail y)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx i.succ.succ
  have h₃ := he.fixed s (Sign.tail_injective hy) (v := v)
    (fun i => hv i.succ.succ) hk (x := fun i => Sign.tail (x i)) hx' hz j
  simp only [Sign.charge_positive] at h₁
  simp only [Sign.charge_negative] at h₂
  exact Layer.limit_of_bond hν hS hp h hT ht hk (fun i => (z i,j)) s hy hx hpos
    h₃ h₁ (h₂.congr fun i => observed_div h _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion
