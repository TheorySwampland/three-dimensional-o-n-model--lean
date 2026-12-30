module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Measure.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Four

/-! Every separated interior pair has vanishing normalized reading in magnetic units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}


open NonGaussian.Bridge.Arm (readCharge)
open Heat.Component (test)

variable {a b y₁ y₂ : ℕ → Site} {N : ℕ → ℝ} {v w : Point 2}

theorem dipole_test {β : ℝ} {R : ℕ} {L : Observable → ℝ}
    (hL : Reader β R L) (t : ℝ) (a b : Site) :
    t^2 * L (Heat.cosine (dipole a b)) =
      L (test t ![0,0] ![a,b]) + L (test t ![1,1] ![a,b]) := by
  have hc (l : Fin 2 → Fin 2) : Continuous (test t l ![a,b]) := by
    unfold test
    fun_prop
  rw [← hL.add _ _ (hc _) (hc _),← hL.smul _ _ (Heat.cosine (dipole a b)).continuous]
  congr 1
  funext σ
  have h : Heat.cosine (dipole a b) σ = ∑ j : Fin 2, (σ a).val j * (σ b).val j := by
    have he := Heat.Kernel.dot (a,b) σ
    rw [Heat.Kernel.realPair_eq] at he
    exact he
  simp only [Pi.smul_apply,smul_eq_mul,h,Pi.add_apply,test,Fin.prod_univ_two,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

include hd

theorem dipole_limit (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (hl : AtCentre m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))
    (hx : m.Limit r (fun i => response (m.law i) (a i) (b i) (N i)) x)
    (he : Eigen (magneticExtension r.K) Δ (95/32) x) (hi : Intrinsic x)
    (hz : Good (![v,w] : Config 2 2))
    (hy : Tendsto (fun i => m.atSite i ∘ ![y₁ i,y₂ i]) atTop (𝓝 ![v,w])) :
    Tendsto (fun i => m.unit r i^2 * response (m.law i) (a i) (b i) (N i)
      (Heat.cosine (dipole (y₁ i) (y₂ i)))) atTop (𝓝 0) := by
  obtain ⟨hn,ht⟩ := m.insert_limit r hd hN hp hl hx he
  have h := (Limit.state m r hx hz ![0,0] hy).add (Limit.state m r hx hz ![1,1] hy)
  rw [hi.two_zero r hd he hn ht hz] at h
  refine h.congr' ?_
  filter_upwards [hl.reader] with i hr
  exact (dipole_test hr _ _ _).symm

theorem moving_zero (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (hl : Regularity m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))
    (hz : Good (![v,w] : Config 2 2))
    (hy : Tendsto (fun i => m.atSite i ∘ ![y₁ i,y₂ i]) atTop (𝓝 ![v,w])) :
    Tendsto (fun i => m.unit r i^2 * response (m.law i) (a i) (b i) (N i)
      (Heat.cosine (dipole (y₁ i) (y₂ i)))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨j,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hk
  obtain ⟨f,hf,x,he,hi,hx⟩ :=
    (m.reindex hj).subsequence r hd (hl.reindex hj.tendsto_atTop)
  let u := (k ∘ j) ∘ f
  have hu : StrictMono u := hj.comp hf
  refine ⟨j ∘ f,?_⟩
  exact ((m.reindex hj).reindex hf).dipole_limit r hd (a := a ∘ u) (b := b ∘ u) (N := N ∘ u)
    (y₁ := y₁ ∘ u) (y₂ := y₂ ∘ u) (fun i => hN (u i)) (fun i => hp (u i))
    (hl.reindex hu.tendsto_atTop).centre hx he hi hz (hy.comp hu.tendsto_atTop)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
