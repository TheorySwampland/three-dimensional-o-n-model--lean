module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Motion

/-!
# Three separated sources and projection to the non-null subspace
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Cubic

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}



variable {A B C : PointSource n} {ξ : ℕ → Fin 3 → Site} {u : Config 2 3}

def triple (ν : ProbabilityMeasure (SpinConfiguration 2)) (A B C : PointSource n)
    (j : ℕ) (x : Fin 3 → Site) : ℝ :=
  ∫ σ, A.X j (QFTInfra.LatticeMaximalCorrelation.translate (x 0) σ) * B.X j (QFTInfra.LatticeMaximalCorrelation.translate (x 1) σ) *
    C.X j (QFTInfra.LatticeMaximalCorrelation.translate (x 2) σ) ∂ν.toMeasure

theorem reading (ν : ProbabilityMeasure (SpinConfiguration 2)) {ι : Type}
    (Y : ι → PointSource n) (l : Fin 3 → ι) (j : ℕ) (x : Fin 3 → Site) :
    PointSource.reading ν Y l j x = triple ν (Y (l 0)) (Y (l 1)) (Y (l 2)) j x := by
  simp only [PointSource.reading,Transfer.productWord,Fin.prod_univ_three,triple]

theorem converges {ι : Type} {H : PointSource.Collection ι} {Y : ι → PointSource n}
    (h : PointSource.Joint ν Y H) {i k l : ι} (hi : (Y i).X = A.X)
    (hk : (Y k).X = B.X) (hl : (Y l).X = C.X)
    (hu : Function.Injective u)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 u)) :
    Tendsto (fun j => triple ν A B C j (ξ j)) atTop (𝓝 (H 3 ![i,k,l] u)) := by
  refine (h.tendsto ![i,k,l] hu hx).congr fun j => ?_
  rw [reading]
  change triple ν (Y i) (Y k) (Y l) j (ξ j) = _
  simp only [triple,hi,hk,hl]

theorem zero (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) {p q r : ℝ}
    (hA : A.Degree p) (hB : B.Degree q) (hC : C.Degree r)
    (i : Fin 3) (hi : (![A,B,C] i).Null)
    (hu : Function.Injective u)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 u)) :
    Tendsto (fun j => triple ν A B C j (ξ j)) atTop (𝓝 0) := by
  have hd (k : Fin 3) : (![A,B,C] k).Degree (![p,q,r] k) := by
    fin_cases k
    · exact hA
    · exact hB
    · exact hC
  refine (PointSource.reading_zero hν ht hn hd (l := id) i hi hu hx).congr fun j => ?_
  exact reading ν ![A,B,C] id j _

theorem bounded (A B C : PointSource n) (j : ℕ) (x : Fin 3 → Site) :
    IsBoundedObservable (fun σ =>
      A.X j (QFTInfra.LatticeMaximalCorrelation.translate (x 0) σ) * B.X j (QFTInfra.LatticeMaximalCorrelation.translate (x 1) σ) *
      C.X j (QFTInfra.LatticeMaximalCorrelation.translate (x 2) σ)) :=
  (((A.bounded j).translate _).mul ((B.bounded j).translate _)).mul
    ((C.bounded j).translate _)

theorem subtract (P : System ν z n E) (A : PointSource n) (x y : E)
    (j : ℕ) (t : Fin 3 → Site) :
    triple ν A (P.source x) (P.source y) j t -
      triple ν A (P.source (x - P.project x)) (P.source y) j t -
      triple ν A (P.source (P.project x)) (P.source (y - P.project y)) j t =
      triple ν A (P.source (P.project x)) (P.source (P.project y)) j t := by
  have hi (v w : E) := (bounded A (P.source v) (P.source w) j t).integrable ν
  unfold triple
  rw [← integral_sub (hi x y) (hi (x - P.project x) y)]
  refine (integral_sub ((hi x y).sub (hi (x - P.project x) y))
    (hi (P.project x) (y - P.project y))).symm.trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [P.sub,Pi.sub_apply]
  ring

theorem project (R : Readings P) {p L : ℝ} (hA : A.Degree p)
    (x y : E) (hu : Function.Injective u)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 u))
    (h : Tendsto (fun j => triple ν A (P.source x) (P.source y) j (ξ j)) atTop (𝓝 L)) :
    Tendsto (fun j => triple ν A (P.quotient.source (P.project x))
      (P.quotient.source (P.project y)) j (ξ j)) atTop (𝓝 L) := by
  obtain ⟨_,h₁⟩ := P.degree (x - P.project x)
  obtain ⟨_,h₂⟩ := P.degree y
  obtain ⟨_,h₃⟩ := P.degree (P.project x)
  obtain ⟨_,h₄⟩ := P.degree (y - P.project y)
  have hx' := zero P.free R.twist R.growing hA h₁ h₂ 1 (P.mem_null.mp (P.sub_project x)) hu hx
  have hy' := zero P.free R.twist R.growing hA h₃ h₄ 2 (P.mem_null.mp (P.sub_project y)) hu hx
  have hs := (h.sub hx').sub hy'
  rw [sub_zero,sub_zero] at hs
  exact hs.congr fun j => subtract P A x y j (ξ j)

theorem rotated (hν : IsFreeBoundaryState betaChi ν) (g : Motion)
    (A B C : PointSource n) (j : ℕ) (x : Fin 3 → Site) :
    triple ν (g.move A) (g.move B) (g.move C) j (g.index ∘ x) = triple ν A B C j x := by
  have h := integral_signedPermutation (Threshold.reflected hν).1.cubic g.1 g.2
    (bounded A B C j x).1
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have ht (a : Site) : QFTInfra.LatticeMaximalCorrelation.translate (g.index a) σ ∘ g.index = QFTInfra.LatticeMaximalCorrelation.translate a (σ ∘ g.index) := by
    funext y
    exact congrArg σ (g.index_add a y).symm
  simp only [Motion.move,Motion.act_apply,Function.comp_apply,ht]
  rfl

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
