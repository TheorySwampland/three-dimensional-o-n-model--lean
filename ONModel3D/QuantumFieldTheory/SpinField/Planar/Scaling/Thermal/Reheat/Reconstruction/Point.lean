module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Every moving separated configuration reads the analytic kernel
of the given limit. The averaging mass of each fixed bump converges
before the support shrinks. All points use the state and normalization
of the selected mesh index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open FirstZero.Ball (RealWord)
open Stress (position)
open Stress.Fixed.Construction.Magnetic (mass_limit average)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
    {M : MomentFamily 2} {K : Kernel 2} {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n}

namespace Reconstruction

variable {μ : FieldLaw 2}

theorem close_window {ρ : ℕ → State} (hS : IsRawField S) (ha : Vanishing a)
    (h : HasFieldLimit atTop (fun k => law (ρ k) S (fun _ => z k) (a k)) μ) (l : Fin n → Fin 2)
    {δ ε : ℝ} {f : Fin n → RealTest} (hf : ∀ i, IsUnitBumpAt (f i) (y i) δ)
    (hε : 0 < ε) (c : ℕ → ℝ)
    (hu : ∀ᶠ k in atTop, ∀ u : Fin n → Site, (∀ i, dist (position (a k) (u i)) (y i) ≤ δ) →
      |(z k).val ^ n * spinMoment (ρ k) l u - c k| ≤ ε / 2) :
    ∀ᶠ k in atTop, dist (c k) (RealWord μ l f) < ε := by
  let m (k : ℕ) := ∏ i, gridMass (a k) (f i)
  let F (k : ℕ) := RealWord (law (ρ k) S (fun _ => z k) (a k)) l f / m k
  have hm : Tendsto m atTop (𝓝 1) := mass_limit ha hf
  have hw := (h.2 n (fun i => componentTest (l i) (f i))).2.2
  have ht : Tendsto F atTop (𝓝 (RealWord μ l f)) := by
    simpa only [div_one] using! hw.div hm one_ne_zero
  filter_upwards [hu, hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with k hk hp hd
  have hc : dist (c k) (F k) ≤ ε / 2 := by
    rw [dist_comm, Real.dist_eq, div_sub' hp.ne', mul_comm (m k), abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (average (ρ k) hS (fun _ => z k) (a k) l hf hk)
  exact (dist_triangle _ (F k) _).trans_lt
    ((add_lt_add_of_le_of_lt hc hd).trans_eq (add_halves ε))

theorem near (ha : Vanishing a) {D : ℝ} (hD : 0 < D)
    (hb : BoxBound (fun j => XY.freeState (b j)) a (fun j _ => z j) D)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ u : Fin n → Site,
      (∀ i, dist (position (a k) (u i)) (y i) ≤ δ) →
      |(z k).val ^ n * spinMoment (XY.freeState (b k)) l u -
        (z k).val ^ n * spinMoment (XY.freeState (b k)) l (x k)| ≤ ε := by
  by_contra! hbad
  let d (j : ℕ) := 1 / (j + 1 : ℝ)
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm (j : ℕ) : ∃ k ≥ j, ∃ u : Fin n → Site,
      (∀ i, dist (position (a k) (u i)) (y i) ≤ d j) ∧
      ε < |(z k).val ^ n * spinMoment (XY.freeState (b k)) l u -
        (z k).val ^ n * spinMoment (XY.freeState (b k)) l (x k)| := by
    obtain ⟨k, h, hk⟩ := ((hbad (d j) (by unfold d; positivity)).and_eventually
      (eventually_ge_atTop j)).exists
    exact ⟨k, hk, h⟩
  choose k hk u hu he using hm
  have hk' := tendsto_atTop_mono hk tendsto_id
  have hnear : Tendsto (fun j => position (a (k j)) ∘ u j) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => hu j i) ht)
  have hd := rigid (a := a ∘ k) (b := b ∘ k) (z := z ∘ k) (x := u) (y := x ∘ k)
    (ha.comp hk') hD (hk'.eventually hb) l hi hnear (hx.comp hk')
  obtain ⟨j,hj⟩ := (hd.abs.eventually_le_const (by rwa [abs_zero] : |(0:ℝ)| < ε)).exists
  exact (he j).not_ge hj

theorem representative (hS : IsRawField S) (ha : Vanishing a) {D : ℝ} (hD : 0 < D)
    (hb : BoxBound (fun j => XY.freeState (b j)) a (fun j _ => z j) D)
    (hl : HasFieldLimit atTop (fun j => law (XY.freeState (b j)) S (fun _ => z j) (a j)) P)
    (hm : RepresentsMoments P M) (hk : RepresentsSeparated M K)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => (z j).val^n * spinMoment (XY.freeState (b j)) l (x j))
      atTop (𝓝 (K n l y)) := by
  have hw := FirstZero.Ball.word_limit hm hk l hi
    Critical.Rotation.radius_tendsto (Critical.Rotation.probes_bump y)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,ht⟩ := near ha hD hb l hi hx (half_pos (half_pos hε))
  obtain ⟨j,hj,hj'⟩ := ((Critical.Rotation.radius_tendsto.eventually_le_const hδ).and
    (Metric.tendsto_nhds.mp hw _ (half_pos hε))).exists
  have hc := close_window hS ha hl l
    (fun i => (Critical.Rotation.probes_bump y j i).mono hj) (half_pos hε) _ ht
  filter_upwards [hc] with k hk'
  exact (dist_triangle _ (RealWord P l (Critical.Rotation.probes y j)) _).trans_lt
    ((add_lt_add hk' hj').trans_eq (add_halves ε))

end Reconstruction

theorem Realization.moving (h : Realization S b a z P) (hS : IsRawField S)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => (z j).val^n * spinMoment (XY.freeState (b j)) l (x j))
      atTop (𝓝 (Equator.Magnetic.kernel P n l y)) := by
  obtain ⟨M,W,hr⟩ := h.reconstructs hS
  obtain ⟨K,hk,_⟩ := FirstZero.Ball.exists_analytic hr
  obtain ⟨D,hD,hb⟩ := h.boxBound hS
  exact Reconstruction.representative hS h.fine hD hb h.field hr.1
    (Equator.Magnetic.represents hr.1 hk) l hi hx

theorem Realization.moving_component (h : Realization S b a z P) (hS : IsRawField S)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => (Real.sqrt 2 * (z j).val)^n * spinMoment (XY.freeState (b j)) l (x j))
      atTop (𝓝 (componentKernel P n l y)) := by
  obtain ⟨M,W,hr⟩ := h.reconstructs hS
  obtain ⟨K,hk,_⟩ := FirstZero.Ball.exists_analytic hr
  have hw := FirstZero.Ball.word_limit hr.1 hk l hi
    Critical.Rotation.radius_tendsto (Critical.Rotation.probes_bump y)
  have hR := reconstructs_smul hr ⟨Real.sqrt 2,Real.sqrt_pos.mpr zero_lt_two⟩
  obtain ⟨K₂,hk₂,_⟩ := FirstZero.Ball.exists_analytic hR
  have hw₂ := FirstZero.Ball.word_limit hR.1 hk₂ l hi
    Critical.Rotation.radius_tendsto (Critical.Rotation.probes_bump y)
  have ht := hw.const_mul ((Real.sqrt 2)^n)
  have he : componentKernel P n l y = (Real.sqrt 2)^n * K n l y := by
    refine (Equator.Magnetic.kernel_eq hR.1 hk₂ l hi).trans ?_
    refine tendsto_nhds_unique_of_eventuallyEq hw₂ ht (Eventually.of_forall fun j => ?_)
    exact mixedMoment_map_smul P _ _
  rw [he]
  have hh := (h.moving hS l hi hx).const_mul ((Real.sqrt 2)^n)
  rw [Equator.Magnetic.kernel_eq hr.1 hk l hi] at hh
  simpa only [mul_pow,mul_assoc] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
