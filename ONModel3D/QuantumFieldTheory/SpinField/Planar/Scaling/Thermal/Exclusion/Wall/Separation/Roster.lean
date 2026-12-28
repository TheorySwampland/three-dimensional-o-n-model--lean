module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Peak

/-! At each accuracy, one actual angular label realizes all events
of a prescribed finite list at once. We allow the output to take
additional values in order to control the omitted probability mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

theorem Access.roster (ha : Access h l j B g b) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (r : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Γ → Decision I, (∀ k, chargeCost (record g Q) b k (F k) < ε) ∧
      ∀ᶠ i in l, ∃ L : Spin → Γ, Measurable L ∧ DependsOn L (B i) ∧
        ∀ k ∈ r, loss vacuum ({σ | L σ = k}.indicator 1) (((F k).pull g).lattice h (j i)) < ε := by
  have hp : 0 < ε / 8 := by positivity
  obtain ⟨s,hr,hs,h₁⟩ := large_roster (record g Q) b r hp
  let δ := ε / 8 / (s.card + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have h₂ : δ * (s.card + 1 : ℝ) = ε / 8 := div_mul_cancel₀ _ (by positivity)
  have h₃ : s.card * δ < ε/8 := by linarith only [h₂,hd]
  have h₄ : δ < ε := by linarith only [h₂,hε,mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hd.le]
  choose F Y hF hY hdY he using fun k => ha k δ hd
  obtain ⟨M,hM,hM'⟩ := peak F hs
  let X := fun i k => ((F k).pull g).lattice h (j i)
  let Z := fun i => (M.pull g).lattice h (j i)
  let R := fun i => 1 + (∑ k ∈ s, ∫ σ, X i k σ ∂vacuum) - 2 * (∫ σ, Z i σ ∂vacuum)
  let q := 1 + (∑ k ∈ s, ∫ x, (F k).read x ∂record g Q) -
    2 * (∫ x, M.read x ∂record g Q)
  have ht : Tendsto R l (𝓝 q) :=
    (tendsto_const_nhds.add (tendsto_finsetSum s fun k _ =>
      record_limit h hν hS hj g (F k))).sub ((record_limit h hν hS hj g M).const_mul 2)
  have hq : q < ε/4 := by
    refine (peak_risk hb hM').trans_lt ?_
    have h₅ := Finset.sum_le_sum (s := s) (fun k _ => (hF k).le)
    rw [Finset.sum_const,nsmul_eq_mul] at h₅
    unfold chargeCost at h₅
    linarith only [h₁,h₃,h₅]
  refine ⟨F,fun k => (hF k).trans h₄,?_⟩
  have hv : ∀ᶠ i in l, ∀ k ∈ s, loss vacuum (X i k) (Y k i) < δ :=
    (eventually_all_finite s.finite_toSet).mpr fun k _ => he k
  filter_upwards [hv,ht.eventually_lt_const hq] with i hi hi'
  obtain ⟨L,hl,hB,hw⟩ := winner hs (fun k => hY k i) (fun k => hdY k i)
  refine ⟨L,hl,hB,fun k hk => ?_⟩
  have hZ (σ : Spin) : ∃ k ∈ s, Z i σ = X i k σ :=
    hM ((Annulus.read t (Window.normalized h (j i) σ)) ∘ g)
  have h₅ := Finset.sum_le_sum (s := s) (fun k hk => (hi k hk).le)
  rw [Finset.sum_const,nsmul_eq_mul] at h₅
  refine (winner_loss (hr hk) (X := X i) (fun _ => lattice_valid h hS _ _)
    (fun k => hY k i) (lattice_valid h hS _ _) hZ hl hw).trans_lt ?_
  change R i + 4 * ∑ k ∈ s, loss vacuum (X i k) (Y k i) < ε
  linarith only [h₃,h₅,hi',hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
