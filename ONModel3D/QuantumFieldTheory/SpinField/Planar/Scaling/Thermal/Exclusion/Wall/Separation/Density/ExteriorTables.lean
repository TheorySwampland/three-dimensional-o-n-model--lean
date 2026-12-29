module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.OuterCells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.FiniteFace

/-! The hypothesis on the magnetic field concerns events on the
exterior of one fixed cube. Its finite magnetic controls suffice to
discard arbitrary weakly invisible readings on the upper exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Shell.Slide (raw upper lower ratioCost)

variable {A : ℕ → Set Site} {K : ℕ → Finset Site} {P : ι → Pair} {D L : ι → Set Site}
    {i k : Fin 3} {n r b : ι → ℕ} {q : ℕ} {s z : ι → ℕ}

variable {x₀ y₀ : ι → Site} {a₀ a₁ a₂ a₃ : ι → ℤ} {B : ℝ}

theorem exterior_cover (h : Realizes ν S p u Q) (hq : 0 < q) :
    Covers h q (Chart.exterior q) := by
  intro L hL
  obtain ⟨α,hα,V,A,I,hv,hg,hw⟩ := Chart.cover h hq hL
  refine ⟨α,hα,V,A,I,hv,hg,?_⟩
  filter_upwards [hw] with m hm
  exact ⟨fun x hx ht => hm.1 x (Shell.on_surface hx).1 (Shell.on_surface hx).2 ht,hm.2⟩

private theorem housed {N r b : ℕ} {x y : Site} {K : Finset Site}
    (hk : box (4*N-1) ⊆ K) (hf : Shell.Fits N r b x y) (k : Fin 3) :
    Shelter k K x y r b := by
  have h₀ (z : Site) (hz : z ∈ (box r : Set Site)) :=
    (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hz
  constructor
  · intro v hv z hz
    refine hk ((StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_)
    rw [Pi.add_apply,Pi.add_apply]
    have h₁ := (hf i).1
    have h₂ := h₀ z hz i
    have := le_abs_self (x i)
    have := neg_le_abs (x i)
    have := abs_le.mp hv
    by_cases h : i = k
    · subst i
      rw [Pi.single_eq_same]
      omega
    rw [Pi.single_eq_of_ne h]
    omega
  intro z hz
  refine hk ((StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_)
  rw [Pi.add_apply]
  have := (hf i).2
  have := h₀ z hz i
  have := le_abs_self (y i)
  have := neg_le_abs (y i)
  omega

theorem discard_of_tables (g : Sheet h l j t I)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hd : ∀ᶠ w in l, D w ⊆ upper i 0 ∩ (A (j w))ᶜ)
    (ho : Opening h A K) (hik : i ≠ k) (hT : Current.BoundedTwist) (hB : 0 < B)
    (hn : Tendsto n l atTop) (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l, Loaded i (left (n w)) (gap (n w)) (x₀ w) (y₀ w) (r w) B (P w))
    (ha : ∀ᶠ w in l, Layout i k (L w) (A (j w)) (n w) q (b w) (u (j w)))
    (hf : ∀ᶠ w in l, r w ≤ q*n w ∧ -((q*n w:ℕ):ℤ) ≤ x₀ w k ∧
      -((q*n w:ℕ):ℤ) ≤ y₀ w k)
    {d : ℕ} (hd' : 0 < d)
    (hk : ∀ᶠ w in l, box (4*(u (j w)/d)-1) ⊆ K (j w))
    (hs : ∀ᶠ w in l, Shell.Fits (u (j w)/d) (r w) (b w) (x₀ w) (y₀ w))
    (ht : OnTables h l j (Chart.exterior d) k P b)
    {c : ℝ} (hc : 0 < c) (hp : ∀ᶠ w in l, c ≤ ((fieldMeasure (P w)).mass : ℝ)) :
    Discards h l j g D (fun w => (normalizedLaw (fieldMeasure (P w))).toMeasure) := by
  have hu : ∀ᶠ w in l, left (n w) ≤ (gap (n w):ℤ) :=
    .of_forall fun w => by unfold left; omega
  have hv := (exterior_cover h hd').tails hd' hj hQ hν hS hk hT hik hB hr hu hl hs ht
  exact discard g hQ hν hS hj hg hd ho hv hik hT hB hn hr hl ha hf
    ((hk.and hs).mono fun _ h => housed h.1 h.2 _) hc hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
