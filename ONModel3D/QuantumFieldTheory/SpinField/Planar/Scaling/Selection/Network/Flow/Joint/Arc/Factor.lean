module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Reconstruct

/-! Lower the stationary cutoff to the actual order of a measured
arc, and split scalar tests into a residue and a velocity test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (specialize)
open Terminal (readJet readJet_local)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_kill residue_read)
open MvPowerSeries Module

variable {ι : Type} [Fintype ι] {Z : ι → MvPowerSeries ι ℝ} {M n : ℕ}
    (hz : ∀ i, constantCoeff (Z i) = 0)

include hz in
theorem reindex {k : ℕ} (hk : n ≤ k) (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) :
    ∃ φ : QuotientRing ι Z k →ₐ[ℝ] RealJet n,
      ∀ p, specialize φ p = specialize ψ p := by
  obtain ⟨a,ha,h⟩ := Cotangent.lift ψ hz hn
  let f := (readJet n).comp a
  have hl : IsLocalHom f := by
    have := readJet_local n
    exact ⟨fun p hp => isUnit_of_map_unit a p (isUnit_of_map_unit (readJet n) _ hp)⟩
  have hf (i : ι) : f (UniqueCFT.Rigidity.Arc.complexSeries ι (Z i)) = 0 := by
    refine (h (Z i)).trans ?_
    rw [read_kill,map_zero]
    rfl
  exact ⟨QuotientRing.evaluate Z k f hk hl hf,h⟩

include hz in
theorem factor (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) :
    ∃ φ : QuotientRing ι Z n →ₐ[ℝ] RealJet n, ∀ p, specialize φ p = specialize ψ p :=
  reindex hz le_rfl hn ψ

include hz in
theorem lower (hn : n+1 ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet (n+1)) :
    ∃ φ : QuotientRing ι Z n →ₐ[ℝ] RealJet n,
      ∀ p, specialize φ p = Jet.project n (specialize ψ p) :=
  factor hz ((Nat.le_succ n).trans hn) ((RealJet.project n).comp ψ)

omit [Fintype ι] in
include hz in
theorem residue (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) (p : MvPowerSeries ι ℝ) :
    RealJet.residue n (ψ (read Z M p)) = constantCoeff p := by
  apply Complex.ofReal_injective
  rw [← RealJet.constant_val,constant_project hz,residue_read]

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 900000 in
theorem split_test (ℓ : Dual ℝ (RealJet (n+1))) :
    ∃ c : ℝ, ∃ μ : Dual ℝ (Jet ℂ n), ∀ x,
      ℓ x = c * RealJet.residue (n+1) x + μ (RealJet.dot n x) := by
  let f := (RealJet.residue (n+1)).toLinearMap.prod (RealJet.dot n)
  have hl : ℓ ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    change (RealJet.residue (n+1) x,RealJet.dot n x) = 0 at hx
    rw [RealJet.separate (congrArg Prod.fst hx) (congrArg Prod.snd hx),map_zero]
  obtain ⟨g,hg⟩ := hl
  refine ⟨g (1,0),g.comp (LinearMap.inr ℝ ℝ (Jet ℂ n)),fun x => ?_⟩
  refine (DFunLike.congr_fun hg x).symm.trans ?_
  change g (RealJet.residue (n+1) x,RealJet.dot n x) = _ + g (0,RealJet.dot n x)
  rw [mul_comm,← smul_eq_mul,← map_smul,← map_add]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
