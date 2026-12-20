module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Pair
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Triple
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Pointwise
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Upper
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Fubini
public import ONModel3D.StatisticalMechanics.LayerBridge.Speed

/-! Comparing the two continuous densities before identifying the
endpoints. The inequality thus holds on the diagonal, independently
of any version of a regular conditional probability. See
os/vector/bridge.md, lines 97–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {B : Finset Site} {i j l : ℤ}

structure Rows (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (B : Finset Site) (i j l : ℤ) where
  pair : C(Pattern N B × Pattern N B,ℝ)
  triple : C(Pattern N B × Pattern N B × Pattern N B,ℝ)
  pair_pos : ∀ p, 0 < pair p
  triple_pos : ∀ p, 0 < triple p
  integral_pair : ∀ F : C(Pattern N B × Pattern N B,ℝ),
    (∫ σ, F (rowAt k B i σ,rowAt k B l σ) ∂μ.toMeasure) =
      ∫ x, ∫ z, F (x,z) * pair (x,z) ∂reference N B ∂reference N B
  integral_triple : ∀ F : C(Pattern N B × Pattern N B × Pattern N B,ℝ),
    (∫ σ, F (rowAt k B i σ,rowAt k B j σ,rowAt k B l σ) ∂μ.toMeasure) =
      ∫ x, ∫ y, ∫ z, F (x,y,z) * triple (x,y,z) ∂reference N B ∂reference N B ∂reference N B

theorem rows_nonempty (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hB : ∀ x ∈ B, x k = 0) (hij : i < j) (hjl : j < l) :
    Nonempty (Rows μ k B i j l) := by
  obtain ⟨p,hp,hi⟩ := exists_pair ht hg hB (hij.trans hjl)
  obtain ⟨q,hq,hj⟩ := exists_triple hg hB hij hjl
  exact ⟨⟨p,q,hp,hq,hi,hj⟩⟩

def wallCost (β : ℝ) (k : Fin 3) (L r : ℕ) : ℝ :=
  12 * |β| * ((2*r+1:ℕ):ℝ) * rim k L

variable {L r : ℕ} {t : ℤ}

theorem Rows.triple_le (D : Rows μ k (face k L) t (t+1+r) (t+(2*r:ℕ)+2))
    (hβ : 0 ≤ β) (hg : IsGibbsState β μ) (x y z : Pattern N (face k L)) :
    D.triple (x,y,z) ≤ Real.exp (wallCost β k L r) * D.pair (x,z) *
      bridge (spin N (face k L) hβ) r (x,y,z) := by
  let B := face k L
  let A := spin N B hβ
  let c := Real.exp (wallCost β k L r)
  have : (reference N B).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw N)
  refine pointwise_le (reference N B) D.triple (joint A r D.pair c) ?_ x y z
  intro f g u hf hg' hu
  let F : C(Pattern N B × Pattern N B × Pattern N B,ℝ) :=
    ⟨fun p => f p.1 * g p.2.1 * u p.2.2,
      ((f.continuous.comp continuous_fst).mul
        (g.continuous.comp (continuous_fst.comp continuous_snd))).mul
        (u.continuous.comp (continuous_snd.comp continuous_snd))⟩
  let G : C(Pattern N B × Pattern N B,ℝ) :=
    ⟨fun p => f p.1 * u p.2 * center A r g p,
      ((f.continuous.comp continuous_fst).mul (u.continuous.comp continuous_snd)).mul
        (center A r g).continuous⟩
  have hc : c = Real.exp (12 * |β| * (wall k L (t+1) (2*r)).card) := by
    rw [wall_card,Nat.cast_mul,← mul_assoc]
    rfl
  have he := triple_upper hβ hg k L t r f g u hf hg' hu
  refine (D.integral_triple F).symm.trans_le (he.trans_eq ?_)
  have ha := integral_joint A r D.pair c f g u
  refine Eq.trans ?_ ((congrArg (c * ·) (D.integral_pair G)).trans ha.symm)
  rw [hc]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
