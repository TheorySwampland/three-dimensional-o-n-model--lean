module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Oriented
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Order
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Truncation at separated configurations. The homogeneous row
provides both the magnetic reading and the bounds on all opposite
pairs required for truncating the temperature table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Dipole (corr)
open Dose (OneArm table)
open Reheat (row kernel)
open Reheat.Reconstruction (ends)
open Equator.Rigid (factor)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {u : ℕ → ℕ} {k : ℕ} {q ε : ℝ} {P Q : FieldLaw 2}

def gridWord (x : Fin (k+k) → Site) : XY.Charge Site :=
  signal (fun i => x (i.castAdd k)) (fun j => x (j.natAdd k))

theorem gridWord_eq (x : Fin (k+k) → Site) :
    gridWord x = Heat.Sign.charge (ends k) x := by
  rw [gridWord,signal,Heat.Sign.charge,Fin.prod_univ_add]
  simp only [Bool.false_eq_true,ite_true,ite_false,Fin.append_left,Fin.append_right,
    ends,Heat.Sign.single,div_eq_mul_inv,Finset.prod_mul_distrib]

def compact (ν : State) (S : LatticeFamily) (p : RealTest) (T : ℕ → ℝ)
    (q : ℝ) (M R : ℕ) (hr : 0 < R) (X : Config 2 (k+k)) : ℝ :=
  factor ν S p R hr ^ k *
    corr (table ν T (M+1) R q) (gridWord (Collision.cell (reciprocal R hr) ∘ X))

theorem rounded_inside (hu : StrictMono u) (hv : ∀ i, 0 < u i)
    {X : Point 2} (hx : ‖X‖ < 1) :
    ∀ᶠ i in atTop, Collision.cell (reciprocal (u i) (hv i)) X ∈ box (u i) := by
  have hl := (tendsto_rounded X).comp
    (Ratio.tendsto_atBot_of_vanishing (vanishing_reciprocal hu hv))
  filter_upwards [hl.norm.eventually_le_const hx] with i hi
  change ‖rounded (reciprocal (u i) (hv i)) X‖ ≤ 1 at hi
  rw [rounded,norm_sample_site,reciprocal] at hi
  exact mem_box_norm.mpr ((inv_mul_le_iff₀ (Nat.cast_pos.mpr (hv i))).mp hi |>.trans
    (by rw [mul_one]))

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) (h : HeatedLimit ν S p T q u Q P)
    {X : Config 2 (k+k)}

include hν hS hp hT hq h

theorem pairs (hi : Function.Injective X) :
    ∃ D ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ a b : Fin k, factor ν S p (u i) (h.pos i) *
      spinTwoPoint (row T q (u i)) (Collision.cell (reciprocal (u i) (h.pos i)) (X (b.natAdd k)) -
        Collision.cell (reciprocal (u i) (h.pos i)) (X (a.castAdd k))) ≤ D := by
  let r := fun i => reciprocal (u i) (h.pos i)
  have hr := vanishing_reciprocal h.strict h.pos
  have hb := (Reheat.eventually_band hT hq h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  let F (a b : Fin k) := kernel P (X (b.natAdd k) - X (a.castAdd k))
  obtain ⟨D,hD⟩ := (Set.finite_range fun z : Fin k × Fin k => F z.1 z.2).bddAbove
  refine ⟨max 0 (D+1),le_max_left _ _,eventually_all.mpr fun a => eventually_all.mpr fun b => ?_⟩
  have hx (j : Fin (k+k)) : Tendsto (fun i => Stress.position (r i) (Collision.cell (r i) (X j)))
      atTop (𝓝 (X j)) :=
    (tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing hr)
  have hd : Tendsto (fun i => Stress.position (r i)
      (Collision.cell (r i) (X (b.natAdd k)) - Collision.cell (r i) (X (a.castAdd k))))
      atTop (𝓝 (X (b.natAdd k) - X (a.castAdd k))) := by
    refine ((hx _).sub (hx _)).congr fun i => ?_
    funext j
    simp only [Stress.position,Pi.sub_apply,Int.cast_sub,mul_sub]
  have he : b.natAdd k ≠ a.castAdd k := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_natAdd,Fin.val_castAdd] at this
    omega
  have hl := Reheat.tendsto_kernel hν hS hp hr hb h.heated (sub_ne_zero.mpr (hi.ne he)) hd
  exact hl.eventually_le_const (lt_of_le_of_lt
    (hD (Set.mem_range_self (a,b))) (lt_of_lt_of_le (lt_add_one D) (le_max_right _ _)))

theorem local_limit (ha : OneArm ν) (hi : Function.Injective X) (hx : ∀ j, ‖X j‖ < 1)
    (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ i in atTop,
      |compact ν S p T q M (u i) (h.pos i) X - Heat.Sign.cosine P (ends k) X| ≤ ε := by
  have hb := (Reheat.eventually_band hT hq h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hl := Heat.Sign.grid hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated (ends k) hi
  obtain ⟨D,hD,hd⟩ := pairs hν hS hp hT hq h hi
  let x i := Collision.cell (reciprocal (u i) (h.pos i)) ∘ X
  have hz : ∀ᶠ i in atTop, ∀ j, x i j ∈ box (u i) :=
    eventually_all.mpr fun j => rounded_inside h.strict h.pos (hx j)
  have ht := truncate hν hS hp ha h.strict.tendsto_atTop h.pos
    (hb.mono fun _ hi' => Set.Ioc_subset_Icc_self hi')
    (fun i (a : Fin k) => x i (a.castAdd k)) (fun i (b : Fin k) => x i (b.natAdd k))
    (hz.mono fun _ hz' _ => hz' _) (hz.mono fun _ hz' _ => hz' _) hD hd (half_pos hε)
  filter_upwards [ht] with M hM
  filter_upwards [hM,(tendsto_iff_dist_tendsto_zero.mp hl).eventually_le_const (half_pos hε)]
    with i hi' hj
  refine (abs_sub_le _ _ _).trans ((add_le_add hi' ?_).trans (add_halves ε).le)
  rw [Real.dist_eq,pow_add,← mul_pow,← sq] at hj
  change |factor ν S p (u i) (h.pos i)^k * corr (row T q (u i)) (gridWord (x i)) - _| ≤ _
  rw [gridWord_eq]
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
