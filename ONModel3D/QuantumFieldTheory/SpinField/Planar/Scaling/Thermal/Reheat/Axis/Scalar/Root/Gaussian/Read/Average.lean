module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Net
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Raw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Affine
import Mathlib.Tactic.Linarith

/-! The reading of the design average of the centered roots converges. The law
of the public design does not depend on the lattice, and the first moments
of the roots are bounded for all designs and rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Stress.Fixed
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (affine)
open Grid.Net (variancePrice capacity)
open scoped Topology

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) {M : ℝ}

private theorem root_affine (ν : Grid.Law) (c : Part) (ℓ : ℝ) (ω : Grid.Net.Public H) :
    Grid.root ν M c (Grid.Net.table W ν H k ℓ M ω) =
      Response.Root.root ν M (affine (polarization c)
        (Grid.Net.table W (XY.freeState NonGaussian.betaChi) H k 1 M ω))
        (Grid.Net.table W ν H k ℓ M ω) := rfl

/-- The centered root as a function of the design and of the spins. -/
def centeredRoot (ν : Grid.Law) (M : ℝ) (c : Part) (ℓ : ℝ) (ω : Grid.Net.Public H) :
    SpinConfiguration 2 → ℝ :=
  Grid.centered ν (Grid.root ν M c (Grid.Net.table W ν H k ℓ M ω))

theorem centeredRoot_measurable (ν : Grid.Law) (M : ℝ) (c : Part) (ℓ : ℝ) :
    Measurable (fun x : Grid.Net.Public H × SpinConfiguration 2 =>
      centeredRoot W H k ν M c ℓ x.1 x.2) := by
  have hT : Grid.MeasurablePlan M (Grid.Net.table W ν H k ℓ M) :=
    Grid.Net.measurable_table _ _ _ _ _ _
  have h := Response.Root.measurable_centered_with
    (V := fun ω => affine (polarization c) (Grid.Net.table W ν H k ℓ M ω)) ν hT
    (Response.Root.measurable_affine hT (polarization c))
  unfold centeredRoot
  exact h

theorem centeredRoot_local (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M) (c : Part) (b : Length.Band) (ℓ : ℝ)
    (ω : Grid.Net.Public H) :
    Continuous (Grid.root (XY.freeState b) M c (Grid.Net.table W (XY.freeState b) H k ℓ M ω)) ∧
      DependsOn (centeredRoot W H k (XY.freeState b) M c ℓ ω)
        (box (Grid.Net.reach ℓ M) : Set Site) := by
  obtain ⟨_,_,hv⟩ := valid W (XY.freeState b) H ℓ hk hM
  exact ⟨roots W (XY.freeState b) H ℓ hk hM ω c,fun σ τ he =>
    congrArg (· - _) ((hv.regular ω).support_root M c he)⟩

private theorem first_moment (hk : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (c : Part) (b : Length.Band) {ℓ : ℝ}
    (hℓ : 4 ≤ ℓ) (ω : Grid.Net.Public H) :
    lpNorm (centeredRoot W H k (XY.freeState b) M c ℓ ω) (1:ℕ) (XY.freeState b).toMeasure ≤
      3 * ((4096:ℝ)/4096) * Grid.momentPrice (Signal.rate (variancePrice W k))
        (max 2 (variancePrice W k)) (capacity k) 1 * M^24 := by
  have hk' : 1 ≤ (k:ℝ) := by linarith
  have hB : 1 ≤ max 2 (variancePrice W k) := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  obtain ⟨_,_,hv⟩ := valid W (XY.freeState b) H ℓ hk' hM
  have hT : Grid.MeasurablePlan M (Grid.Net.table W (XY.freeState b) H k ℓ M) :=
    Grid.Net.measurable_table _ _ _ _ _ _
  have hV : Response.Root.Bounded (Grid.Net.table W (XY.freeState b) H k ℓ M ω) M 4096
      (affine (polarization c) (Grid.Net.table W (XY.freeState b) H k ℓ M ω)) := by
    intro n _ i hi b
    exact Chain.weight_bound n c hM (Response.Root.pos_bound (hv.regular ω).center hi) b
  have hm := (Response.Root.measurable_root_with (XY.freeState b) hT
    (Response.Root.measurable_affine hT (polarization c))).comp
      (measurable_const (a := ω) |>.prodMk measurable_id)
  exact (Volume.centered_bound (p := 1) (μ := XY.freeState b) (Signal.rate_pos (variancePrice W k))
    hB hM (by norm_num : (0:ℝ) ≤ 4096) hV le_rfl (Grid.Net.channels hk' hM)
    (fun u => controlled_channel W b _ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _)
    (fun i _ _ => controlled_channel W b _ hk hℓ (H.range ω.2.2 i).2 _ _ _ _)
    (fun u => controlled_channel W b _ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _) hm).2

theorem centeredRoot_bound (hk : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (c : Part) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (b : Length.Band) (ℓ : ℝ), 4 ≤ ℓ → ∀ ω,
      (∫ σ, |centeredRoot W H k (XY.freeState b) M c ℓ ω σ| ∂(XY.freeState b).toMeasure) ≤ A := by
  refine ⟨|3 * ((4096:ℝ)/4096) * Grid.momentPrice (Signal.rate (variancePrice W k))
    (max 2 (variancePrice W k)) (capacity k) 1 * M^24|,abs_nonneg _,?_⟩
  intro b ℓ hℓ ω
  have h := first_moment W H k hk hM c b hℓ ω
  have hc : Continuous (centeredRoot W H k (XY.freeState b) M c ℓ ω) :=
    (centeredRoot_local W H k (by linarith) hM c b ℓ ω).1.sub continuous_const
  rw [Nat.cast_one,lpNorm_one_eq_integral_norm hc.aestronglyMeasurable] at h
  exact h.trans (le_abs_self _)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}

theorem average_value (t : Spacing) (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hk : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hsize : 204 * t.val * M ≤ ρ) (Q : FieldLaw 2) (p : Part) (l : Fin n → Fin 2)
    {y : Config 2 n} (hy : Apart (2*ρ) y) :
    ∃ V : ℝ, ∀ r : NetRow S Q y t, Tendsto (fun j => entry (r.b j) (r.z j)
      (fun σ => ∫ ω, centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω σ
        ∂(Grid.Net.law H).toMeasure) l (r.w j)) atTop (𝓝 V) := by
  let v (ω : Grid.Net.Public H) := affine (polarization p)
    (Grid.Net.table W (XY.freeState NonGaussian.betaChi) H k 1 M ω)
  let y₀ : Config 2 0 := Fin.elim0
  have hy₀ : Apart (2*ρ) y₀ := ⟨fun i => i.elim0,fun i => i.elim0⟩
  have hyi : Function.Injective y := fun i j hij => by
    by_contra hne
    have := hy.2 i j hne
    rw [hij,sub_self,norm_zero] at this
    linarith
  choose V hV using fun ω => root_value W H k t ω hS hg hη hc hC hk hM (v ω) hρ hρ' hsize Q l hy
  choose U hU using fun ω => root_value W H k t ω hS hg hη hc hC hk hM (v ω) hρ hρ' hsize Q
    Fin.elim0 hy₀
  obtain ⟨E,hE⟩ := polynomial_limit (D := Fin 0) (S := S) (Q := Q) hS hg hη hc hC Fin.elim0
    (f := Fin.elim0) (fun i => i.elim0) l hyi hρ (fun i => i.elim0)
    (fun i j hij => by linarith [hy.2 i j hij]) (MvPolynomial.C 1)
  obtain ⟨B,hB,hent⟩ := entry_bound (S := S) hg hη hc hC hρ hρ'
  obtain ⟨A,hA,hbound⟩ := centeredRoot_bound W H k hk hM p
  refine ⟨∫ ω, (V ω - U ω * E) ∂(Grid.Net.law H).toMeasure,fun r => ?_⟩
  let r₀ : NetRow S Q y₀ t := {
    b := r.b, a := r.a, z := r.z, w := fun _ => Fin.elim0, real := r.real
    near := by
      rw [show (fun j => position (r.a j) ∘ (Fin.elim0 : Fin 0 → Site)) = fun _ => y₀ from
        funext fun _ => Subsingleton.elim _ _]
      exact tendsto_const_nhds
    ℓ := r.ℓ, exact := r.exact }
  have hℓ : ∀ᶠ j in atTop, 4 ≤ r.ℓ j ∧ (r.a j).val * (⌊ρ * (r.a j).val⁻¹⌋₊ : ℕ) ≤ ρ ∧
      Grid.Net.reach (r.ℓ j) M ≤ ⌊ρ * (r.a j).val⁻¹⌋₊ :=
    net_size t hM hρ hsize r
  have hnear := r.apart hρ hy
  have hone := hE r.toRow
  simp only [MvPolynomial.eval_C] at hone
  have hpoint (ω) : Tendsto (fun j => entry (r.b j) (r.z j)
      (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω) l (r.w j)) atTop
        (𝓝 (V ω - U ω * E)) := by
    refine ((hV ω r).sub ((hU ω r₀).mul hone)).congr fun j => ?_
    exact (entry_centered (r.b j) (r.z j) l (r.w j)
      (centeredRoot_local W H k (by linarith) hM p (r.b j) (r.ℓ j) ω).1).symm
  have hdom : ∀ᶠ j in atTop, ∀ ω, ‖entry (r.b j) (r.z j)
      (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω) l (r.w j)‖ ≤ B^n * A := by
    filter_upwards [hℓ,hent Q r.b r.a r.z r.real,hnear] with j hj he hn ω
    obtain ⟨hc,hdep⟩ := centeredRoot_local W H k (by linarith) hM p (r.b j) (r.ℓ j) ω
    have hc' : Continuous (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω) :=
      hc.sub continuous_const
    refine (he n l (r.w j) hn _ hj.2.1 _ hc' (hdep.mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset hj.2.2)))).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB n))
    exact (project_first (r.b j) _ hc').trans (hbound (r.b j) (r.ℓ j) hj.1 ω)
  have havg (j : ℕ) (hj : 4 ≤ r.ℓ j) := entry_average (Grid.Net.law H) (r.b j) (r.z j) l (r.w j)
    (centeredRoot_measurable W H k (XY.freeState (r.b j)) M p (r.ℓ j))
    (fun ω => (((centeredRoot_local W H k (by linarith) hM p (r.b j) (r.ℓ j) ω).1.sub
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _) :
        Integrable (centeredRoot W H k (XY.freeState (r.b j)) M p (r.ℓ j) ω)
          (XY.freeState (r.b j)).toMeasure)) (hbound (r.b j) (r.ℓ j) hj)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (Grid.Net.law H).toMeasure) (fun _ => B^n * A)
    (hℓ.mono fun j hj => (havg j hj.1).1) (hdom.mono fun j hj => .of_forall hj)
    (integrable_const _) (.of_forall hpoint)
  exact hlim.congr' (hℓ.mono fun j hj => (havg j hj.1).2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
