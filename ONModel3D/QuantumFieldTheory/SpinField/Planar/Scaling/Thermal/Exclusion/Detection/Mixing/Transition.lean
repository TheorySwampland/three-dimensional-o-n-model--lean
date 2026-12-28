module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Observation

/-! Translate by one lattice layer and condition on the entire zero
plane. Iterating this contraction gives the actual conditional mean at
every later plane for any observable below the initial plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open CenterPlane (observed_le)
open Stiffness.Markov (given reindex reindex_symm condExp_reindex)
open Positive.Transfer (plane atPlane preserving forward advance)
open Positive.Cross (Space wave wave_eq at_wave backward)
open Positive.Cross.Plane (embed shift)

def transition : Space →L[ℝ] Space :=
  embed.toContinuousLinearMap.comp
    ((condExpL2 ℝ ℝ (observed_le 2 (plane 0))).comp shift.toContinuousLinearMap)

theorem transition_bound : ‖transition‖ ≤ 1 := by
  refine transition.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  change ‖embed (condExpL2 ℝ ℝ (observed_le 2 (plane 0)) (shift x))‖ ≤ ‖x‖
  rw [embed.norm_map]
  exact (norm_condExpL2_le (𝕜 := ℝ) (observed_le 2 (plane 0)) (shift x)).trans_eq (shift.norm_map x)

theorem transition_plane (x : Space) :
    given Positive.Transfer.law (plane 1) x =ᵐ[vacuum] atPlane 1 (transition x) := by
  let e := Positive.Transfer.move 1
  have ht (y : Site) : e y ∈ plane 1 ↔ y ∈ plane 0 := by
    change e y 2 = (↑(1:ℕ) : ℤ) ↔ y 2 = (↑(0:ℕ) : ℤ)
    simp [e,Positive.Transfer.move]
  let G := ⇑x ∘ reindex e.symm
  have hi : Integrable G vacuum :=
    (backward 1).integrable_comp_of_integrable ((Lp.memLp x).integrable one_le_two)
  have he : (fun σ => G (reindex e σ)) = ⇑x :=
    funext fun σ => congrArg (⇑x) (reindex_symm e σ)
  have h := condExp_reindex e (preserving 1) ht hi
  rw [he] at h
  have hp : ⇑(transition x) =ᵐ[vacuum] given Positive.Transfer.law (plane 0) G := by
    have hc := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (observed_le 2 (plane 0))
      (Lp.memLp (shift x))
    rw [Lp.toLp_coeFn] at hc
    exact hc.trans (condExp_congr_ae (Lp.coeFn_compMeasurePreserving x (backward 1)))
  exact h.trans ((preserving 1).quasiMeasurePreserving.ae hp.symm)

theorem transition_step {p : ℕ} {X : Observable}
    (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) :
    wave (p+1) X = transition (wave p X) := by
  let v := wave p X
  have h := advance (p := p) ((Lp.memLp v).integrable one_le_two) (transition_plane v)
  have he := (forward hx).trans ((condExp_congr_ae (at_wave p X).symm).trans h)
  exact (wave_eq (Lp.memLp (transition v)) he).trans (Lp.toLp_coeFn _ _)

theorem transition_pow {p : ℕ} {X : Observable}
    (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) (n : ℕ) :
    wave (p+n) X = (transition^n) (wave p X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : DependsOn X (Stiffness.Markov.lower 2 ((p+n:ℕ):ℤ)) :=
      hx.mono fun x hx => le_trans (show x 2 ≤ (p:ℤ) from hx) (by omega)
    rw [← Nat.add_assoc,transition_step hh,ih,pow_succ']
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
