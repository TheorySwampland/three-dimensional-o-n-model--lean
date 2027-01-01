module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Pair

/-! The local exterior kernel uses every legal marked exterior.
Every coordinate is a continuous real functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Network Network.Flow
open Slot (Mass readAt pairing)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset
open Magnetic.Germ (specialize formal)
open scoped Classical

variable {n M : ℕ} {κ ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Network.Flow.Frame κ} {u : ℝ}

def probe (a : Values n (X →L[ℝ] ℝ)) (L : Dual ℝ (Jet ℂ n)) :
    Values n X →L[ℝ] ℝ :=
  ∑ i, ∑ j, L (basis n i * basis n j) • (a i).comp (ContinuousLinearMap.proj j)

theorem probe_apply (a : Values n (X →L[ℝ] ℝ)) (L : Dual ℝ (Jet ℂ n)) (v : Values n X) :
    probe a L v = L (pair a v) := by
  simp only [probe,pair,evaluate,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,
    _root_.sum_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

abbrev Probes (n : ℕ) (F : Network.Flow.Frame κ) (u : ℝ) := Family → Values n (Mass F u →L[ℝ] ℝ)

def kernel (P : Probes n F u) : Submodule ℝ (Values n (Mass F u)) :=
  ⨅ O : Family, ⨅ _ : Exterior F u O, ⨅ L : Dual ℝ (Jet ℂ n), (probe (P O) L).ker

theorem mem_kernel {P : Probes n F u} {v : Values n (Mass F u)} :
    v ∈ kernel P ↔ ∀ O, Exterior F u O → pair (P O) v = 0 := by
  simp only [kernel,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,probe_apply,
    Module.forall_dual_apply_eq_zero_iff]

def letterKernel {A : Type} [Fintype A] (P : Probes n F u) :
    Submodule ℝ (Values n (A → Mass F u)) :=
  ⨅ a : A, (kernel P).comap
    (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj a).comp
      (ContinuousLinearMap.proj i)).toLinearMap

theorem mem_letterKernel {A : Type} [Fintype A] {P : Probes n F u} {v : Values n (A → Mass F u)} :
    v ∈ letterKernel P ↔ ∀ a, (fun i => v i a) ∈ kernel P := by
  rw [letterKernel,Submodule.mem_iInf]
  rfl

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (η : Wide) (o : F.Tables) (y : (ι → ℝ) → Table.Map F.Tone)

def exteriorRead : Probes n F u := fun O =>
  expand hn ψ (pairing hA hu η O o ∘ y)

theorem read_expand (hy : AnalyticAt ℝ y 0) (O : Family)
    {v : (ι → ℝ) → Mass F u} (hv : AnalyticAt ℝ v 0) :
    pair (exteriorRead hn ψ hA hu η o y O) (expand hn ψ v) =
      specialize ψ (formal (fun z => pairing hA hu η O o (y z) (v z))) :=
  pair_expand hn ψ ((Slot.pairing_analytic hA hu η O o _).comp hy) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
