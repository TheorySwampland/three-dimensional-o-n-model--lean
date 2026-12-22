module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Observable

/-! Recover each signed complex word from its four real components. Every term uses the same labels, base points and axial units as the underlying spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open Insertion (charge color Tag eval)

def tag : Label → Fin 2 → Tag
  | .plus | .minus => ![0,1]
  | .doublePlus | .doubleMinus => ![2,3]

def phase : Label → Fin 2 → ℂ
  | .plus | .doublePlus => ![1,Complex.I]
  | .minus | .doubleMinus => ![1,-Complex.I]

theorem component (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (p : Label) (x : Site) (σ : SpinConfiguration 2) :
    Cartesian.amplitude ν R p x σ =
      ∑ j, phase p j * (Cartesian.part (color (tag p j))
        (Cartesian.amplitude ν R (charge (tag p j)) x σ) : ℂ) := by
  have hp : Cartesian.amplitude ν R .minus x σ =
      starRingEnd ℂ (Cartesian.amplitude ν R .plus x σ) :=
    Cartesian.amplitude_flip ν R .plus x σ
  have hd : Cartesian.amplitude ν R .doubleMinus x σ =
      starRingEnd ℂ (Cartesian.amplitude ν R .doublePlus x σ) :=
    Cartesian.amplitude_flip ν R .doublePlus x σ
  cases p <;> apply Complex.ext <;>
    simp [Fin.sum_univ_two,phase,tag,charge,color,Cartesian.part,hp,hd]

def tags (q : Fin k → Label) (b : Fin k → Fin 2) (i : Fin k) := tag (q i) (b i)

def factor (q : Fin k → Label) (b : Fin k → Fin 2) :=
  (∏ i, phase (q i) (b i)).re

theorem at_site (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (x : Fin k → Site) (σ : SpinConfiguration 2) :
    (Word.read ν R q x σ).re = ∑ b, factor q b *
      observable ν R (charge ∘ tags q b) (color ∘ tags q b) x σ := by
  rw [Cartesian.read_prod]
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun i _ => component ν R (q i) (x i) σ)
  rw [he,Fintype.prod_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.prod_mul_distrib,← Complex.ofReal_prod,Complex.mul_re]
  simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,factor,tags,
    observable,Function.comp_apply]

theorem expansion (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (x : Fin k → Site) :
    kernel ν R q x = ∑ b, factor q b * Cartesian.lattice ν R
      (charge ∘ tags q b) (color ∘ tags q b) x := by
  rw [Word.kernel_eq]
  simp_rw [at_site]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => integral_const_mul ..
  intro b _
  exact ((observable_cont ..).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _

theorem resolve [f.NeBot] (h : Limit.Joint ν η f v) (q : Fin k → Label)
    (hx : Function.Injective X) :
    Limit.value ν f v q X = ∑ b, factor q b * eval ν f v (tags q b) X := by
  have ht := Spatial.lift_index h.grows X
  have hu := tendsto_finsetSum Finset.univ fun b _ =>
    (Cartesian.moving h (u := id) tendsto_id (charge ∘ tags q b) (color ∘ tags q b)
      hx ht).const_mul (factor q b)
  exact tendsto_nhds_unique (h.point q hx)
    (hu.congr fun a => (expansion ν (2^v a) q (Spatial.index (v a) ∘ X)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
