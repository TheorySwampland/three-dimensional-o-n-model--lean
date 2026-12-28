module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Experiment
import Mathlib.Tactic.Linarith

/-! # From signed tensor costs to sparse heat readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable {T : ℕ → Stencil} {R : ℕ → ℕ} {W : ℕ → Column} {e : Experiment ν}

/-- The column may be selected separately on each finite block.
Only its initial square and the signed sum of its one-step fees enter. -/
def Budget (ν : Collision.State) (T : ℕ → Stencil) (R : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ L ≥ N, ∀ᶠ n in atTop, ∃ W,
    Represents T R W ∧ energy ν (n+1) (W (n+1)) ≤ C ∧ bill ν W L n ≤ η*L

theorem Budget.small (h : Budget ν T R) (hν : IsFreeBoundaryState betaChi ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range L, Mirror.reading (mirrors T R ν) (multiple (index (2^i)) n)) <
        L * ε := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (864 * C / ε)
  obtain ⟨L,hL,hl⟩ := hC (ε/1728) (by positivity) N
  have he : 864 * C < L * ε := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hL))
  refine ⟨L,?_⟩
  filter_upwards [hl] with n hn
  obtain ⟨V,hV,h₀,h₁⟩ := hn
  exact (hV.sum hν L n).trans_lt (by linarith only [he,h₀,h₁])

theorem Budget.sparse (h : Budget ν T R) (hν : IsFreeBoundaryState betaChi ν)
    (he : e.mirror = mirrors T R ν) : (e.trial hν).Sparse := by
  intro ε hε
  obtain ⟨L,hL⟩ := h.small hν hε
  refine ⟨(Finset.range L).image (fun i => index (2^i)),?_⟩
  filter_upwards [hL] with n hn
  by_contra! hbad
  apply hn.not_ge
  have hs := Finset.sum_le_sum (s := Finset.range L)
    (fun i hi => hbad (index (2^i)) (Finset.mem_image_of_mem _ hi))
  simpa only [Experiment.heat,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hs

theorem Represents.budget (h : Represents T R W) {C : ℝ}
    (hc : ∀ᶠ d in atTop, energy ν d (W d) ≤ C)
    (hr : ∀ η : ℝ, 0 < η → ∀ᶠ d in atTop, rate ν W d ≤ η) : Budget ν T R := by
  refine ⟨C,fun η hη N => ⟨N,le_rfl,?_⟩⟩
  obtain ⟨n,h₀⟩ := eventually_atTop.mp (hc.and (hr η hη))
  filter_upwards [eventually_ge_atTop n] with j hj
  refine ⟨W,h,(h₀ (j+1) (by omega)).1,?_⟩
  have h₁ (i : ℕ) : rate ν W (2^i * (j+1)) ≤ η :=
    (h₀ _ ((show n ≤ j+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity)))).2
  simpa only [bill,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (N:ℝ)] using
    Finset.sum_le_sum (s := Finset.range N) (fun i _ => h₁ i)

theorem sparse (hν : IsFreeBoundaryState betaChi ν) (he : e.mirror = mirrors T R ν)
    {C : ℝ} (hc : ∀ᶠ d in atTop, energy ν d (sample T R d) ≤ C)
    (hr : ∀ η : ℝ, 0 < η → ∀ᶠ d in atTop, rate ν (sample T R) d ≤ η) :
    (e.trial hν).Sparse :=
  ((represents T R).budget hc hr).sparse hν he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
