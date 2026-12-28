module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Stationary
import Mathlib.Tactic.Ring

/-! A local test for inversion with no dimension supplied in advance.
The logarithmic derivative of the measured probe norm determines the
coefficient of the time variation at each lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice

open Critical Critical.Interaction NonGaussian Scaling Selection FirstZero.Ball
open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT (timeWardVariation exists_timeWardVariation)
open scoped Topology

variable {n : ℕ} {μ : FieldLaw 2} {M : MomentFamily 2} {p : RealTest}
    {Δ : ℝ} {l : Fin n → Fin 2} {f u v : Fin n → RealTest}

/-- Sum the single-slot variations in one fixed order of spin labels. -/
def insert (μ : FieldLaw 2) (l : Fin n → Fin 2) (f u : Fin n → RealTest) : ℝ :=
  ∑ i, RealWord μ l (Function.update f i (u i))

private theorem product_replace (ω : Field 2) (i : Fin n) (x : RealTest) :
    (∏ j, ω (componentTest (l j) (Function.update f i x j))) =
      (∏ j ∈ Finset.univ.erase i, ω (componentTest (l j) (f j))) *
        ω (componentTest (l i) x) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

theorem insert_linear (hm : RepresentsMoments μ M)
    (l : Fin n → Fin 2) (f u v : Fin n → RealTest) (s t : ℝ) :
    insert μ l f (s • u + t • v) = s * insert μ l f u + t * insert μ l f v := by
  rw [insert, insert, insert, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := (hm n l (Function.update f i (u i))).1.const_mul s
  have hv := (hm n l (Function.update f i (v i))).1.const_mul t
  unfold RealWord mixedMoment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hu hv]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [product_replace]
  simp only [Pi.add_apply, Pi.smul_apply, componentTest, map_add, map_smul,
    smul_eq_mul]
  ring

variable {ν : Collision.State} {S : LatticeFamily} {X : ℕ → FieldLaw 2}

theorem tendsto_insert (hl : HasFieldLimit atTop X μ) (l : Fin n → Fin 2)
    (f u : Fin n → RealTest) :
    Tendsto (fun j => insert (X j) l f u) atTop (𝓝 (insert μ l f u)) :=
  tendsto_finsetSum _ fun i _ => (hl.2 n (fun k =>
    componentTest (l k) (Function.update f i (u i) k))).2.2

/-- Interpolate between two fixed variations by a measured second moment. -/
def residual (μ : FieldLaw 2) (p : RealTest) (l : Fin n → Fin 2)
    (f u v : Fin n → RealTest) : ℝ :=
  let d := -Observation.rate μ p
  (1 - d) * insert μ l f u + d * insert μ l f v

theorem tendsto_residual (hl : HasFieldLimit atTop X μ) (l : Fin n → Fin 2)
    (p : RealTest) (f u v : Fin n → RealTest) :
    Tendsto (fun j => residual (X j) p l f u v) atTop (𝓝 (residual μ p l f u v)) :=
  let hd := (Observation.sync_rate hl p).neg
  ((tendsto_const_nhds.sub hd).mul (tendsto_insert hl l f u)).add
    (hd.mul (tendsto_insert hl l f v))

theorem residual_eq (hm : RepresentsMoments μ M) (hd : Observation.rate μ p = -Δ)
    (l : Fin n → Fin 2) {g : Fin n → RealTest}
    (hu : ∀ i x, u i x = timeWardVariation 0 (f i) x)
    (hv : ∀ i x, v i x = timeWardVariation 1 (f i) x)
    (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) :
    residual μ p l f u v = insert μ l f g := by
  have he : g = (1 - Δ) • u + Δ • v := by
    funext i
    apply SchwartzMap.ext
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
      smul_eq_mul, hg, hu, hv, timeWardVariation]
    ring
  simp only [residual, hd, neg_neg, he, insert_linear hm]

/-- A local vanishing test using only mixed moments at the given mesh. -/
def Tested (X : ℕ → FieldLaw 2) (p : RealTest) (l : Fin n → Fin 2) : Prop :=
  ∃ (x : Config 2 n) (U : Set (Config 2 n)),
    Function.Injective x ∧ U ∈ 𝓝 x ∧
      ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) → FirstZero.Ball.Separate f →
        (∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) → y ∈ U) →
        ∀ u v : Fin n → RealTest, (∀ i x, u i x = timeWardVariation 0 (f i) x) →
          (∀ i x, v i x = timeWardVariation 1 (f i) x) →
          Tendsto (fun j => residual (X j) p l f u v) atTop (𝓝 0)

theorem tested_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ)
    (hl : HasFieldLimit atTop X μ) :
    Tested X p l ↔ Ward.Tested μ Δ l := by
  obtain ⟨_, M, _, _, hr, _⟩ := analytic_cluster hν hS hp hμ
  have hd := Observation.rate_eq_neg hν hS hp hμ hs
  constructor
  · rintro ⟨x, U, hx, hU, ht⟩
    refine ⟨x, U, hx, hU, ?_⟩
    intro f hf hsep hu g hg
    choose u ha using fun i => exists_timeWardVariation 0 (f i) (hf i)
    choose v hb using fun i => exists_timeWardVariation 1 (f i) (hf i)
    exact (residual_eq hr.1 hd l ha hb hg).symm.trans
      (tendsto_nhds_unique (tendsto_residual hl l p f u v) (ht f hf hsep hu u v ha hb))
  · rintro ⟨x, U, hx, hU, ht⟩
    refine ⟨x, U, hx, hU, ?_⟩
    intro f hf hsep hu u v ha hb
    choose g hg using fun i => exists_timeWardVariation Δ (f i) (hf i)
    have he : residual μ p l f u v = 0 :=
      (residual_eq hr.1 hd l ha hb hg).trans (ht f hf hsep hu g hg)
    exact he ▸ tendsto_residual hl l p f u v

/-- For each label there may be a different open test region. Odd words
and two-point functions require no additional estimates. -/
def Vanishes (X : ℕ → FieldLaw 2) (p : RealTest) : Prop :=
  ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Tested X p l

theorem vanishes_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ)
    (hl : HasFieldLimit atTop X μ) :
    Vanishes X p ↔ Patch μ Δ := by
  rw [patch_iff_tested hν hS hp hμ hs]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => tested_iff hν hS hp hμ hs hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice
