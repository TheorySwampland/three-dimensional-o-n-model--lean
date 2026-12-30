module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Correction.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Correction.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Projection.Pair

/-! The nonlinear thermal response tends to the strain pairing on bounded regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Stress (position)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing probe kernel windowBox grid factor)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity linearArray full correctionArray continuous_probe reportBox)
open Response.Root (Scale)
open Selection.Network.Eliminate.Origin.Cap.Law (answer root_count Spread)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ K δ : ℝ}

theorem Sequence.corrected (r : Sequence S Q) (d : Design) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hu : ρ ≤ 1)
    (hK : 0 < K) (m : ℕ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
      let n := r.n i
      let ν := XY.freeState (r.b i)
      let z := fun _ : Spacing => r.z i
      let H := Grid.heights d.k d.height
      ∀ {x : Fin m → Site} {R : Finset Site}, Spread ⌊ρ*n⌋₊ x R → ∀ a ∈ R, ∀ B : Potential,
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ K) → ∀ l : Fin m → Fin 2,
        |pairing ν (full ν d.window H d.k n h (depth d.A h) B a) a (probe z n h l x) -
          pairing ν (linearArray ν d.window H d.k d.A B h n a) a (probe z n h l x)| ≤ δ := by
  obtain ⟨a,ha,_,ho⟩ := Taylor.odd_gain
  obtain ⟨p,hp,_,he⟩ := Taylor.even_gain
  obtain ⟨D,hD,hpair⟩ := r.paired hg hη hc hC d.hA hρ hu m
  have hδ' : 0 < δ/(2*D) := by positivity
  let price (j : ℕ) := 3 * Response.Root.price d.window d.k j (24*(6*K))
  have h₁ := r.gained (ε := a) ho (by positivity) (j := 1) (by push_cast; ring) ha
    d.hA hρ hu (price 1) hδ'
  have h₂ := r.gained (ε := p-1) he (zero_lt_one.trans hp) (j := 2) (by push_cast; ring) (sub_pos.mpr hp)
    d.hA hρ hu (price 2) hδ'
  filter_upwards [h₁,h₂,hpair,Response.Root.coarse_scale d.hA] with h h₁ h₂ hpair hs
  filter_upwards [h₁,h₂,hpair,r.fine.eventually hs] with i h₁ h₂ hpair s
  intro n ν z H x R hx y hy B hB l
  have hv := Selection.Observation.Estimate.Discrete.Common.Stokes.regular B hK
    (fun i j => hB i j 3 (by decide)) (fun i j => hB i j 4 le_rfl)
  have hq := Taylor.quadratic s (r.b i) d.window H d.hk hv y
  have hw := Taylor.remainder s (r.b i) d.window H d.hk hv y
  have bound {X : Observable} {T : ℝ} (hX : Taylor.Reading (r.b i) (reportBox n d.A h) X T)
      (hX' : Volume.prediction (r.b i) X ⌊ρ*n⌋₊ ≤ δ/(2*D)) :
      |pairing ν X y (probe z n h l x)| ≤ δ/2 := by
    refine (hpair hx y hy X hX.scalar.continuous hX.scalar.support l).trans ?_
    refine (mul_le_mul_of_nonneg_left hX' hD.le).trans_eq ?_
    field_simp
  rw [full_pairing d s (r.b i) hv y (continuous_probe z n h l x)]
  exact ((abs_add_le ..).trans (add_le_add (bound hq.1 (h₁ _ hq.1 hq.2))
    (bound hw (h₂ _ hw trivial)))).trans_eq (add_halves δ)

/-- Integrate the linear Taylor term over the selected lattice roots. -/
def linear (d : Design) (b : Length.Band) (n : ℕ) (h : ℝ) (B : Potential)
    (R : Finset Site) (Y : Observable) : ℝ :=
  let ν := XY.freeState b
  (mesh n).val^3 * ∑ a ∈ R, pairing ν
    (linearArray ν d.window (Grid.heights d.k d.height) d.k d.A B h n a) a Y

theorem Sequence.linearized (r : Sequence S Q) (d : Design) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hu : ρ ≤ 1)
    {D : ℝ} (hD : 0 < D) (hK : 0 < K) (m : ℕ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
      let n := r.n i
      let ν := XY.freeState (r.b i)
      let z := fun _ : Spacing => r.z i
      ∀ {N : ℕ} {x : Fin m → Site} {R : Finset Site} {B : Potential}, 0 < N →
        (N:ℝ)/n ≤ D → R ⊆ box N → Spread ⌊ρ*n⌋₊ x R →
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ K) → ∀ l : Fin m → Fin 2,
        |answer ν d.window (Grid.heights d.k d.height) d.k n d.A h z l x B R -
          linear d (r.b i) n h B R (probe z n h l x)| ≤ δ := by
  filter_upwards [r.corrected d hg hη hc hC hρ hu hK m
    (show 0 < δ/(27*D^3) by positivity)] with h ht
  filter_upwards [ht] with i hi
  intro n ν z N x R B hN hd hR hx hB l
  have hm := pow_pos (mesh n).property 3
  rw [answer,linear]
  dsimp only
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a ha => hi hx a ha B hB l)) hm.le).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (root_count (r.lattice i) hN hd hR) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
