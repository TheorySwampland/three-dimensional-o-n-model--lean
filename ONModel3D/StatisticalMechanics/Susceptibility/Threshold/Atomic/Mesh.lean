module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow

/-! A fixed integer enlargement changes the mesh and the probe unit
together. Each exterior monomial picks up one power of the same factor
per letter, and that factor tends to one at a scaling law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond.Single (reciprocalScale)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Planar.Recovery.Layer.Match.Sphere (unit Row)
open Stress.Multiple.Expansion.Window (placeTest placeTest_zero)
open Stress.Shear.Net.Window (Atom)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {Y : ℕ → Bond.Observable} {p : Ultrafilter ℕ}
    {Δ : ℝ} {t : Spacing} {n : ℕ}

private theorem shrink (R : Row) (Δ : ℝ) (t : Spacing) (ω : Field 2) :
    (R.shrink Δ t).apply ω = R.apply (Bond.Single.field Δ t ω) := by
  symm
  refine congrArg R.rule (funext fun i => ?_)
  change t.val ^ (Δ-3) * ω (Dilation.pull (reciprocalScale t)
    (componentTest (N := 2) (R.color i) (R.test i))) =
    ω (componentTest (N := 2) (R.color i) (placeTest Δ t 0 (R.test i)))
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (Dilation.space t).surjective y
  change t.val ^ (Δ-3) • componentTest (N := 2) (R.color i) (R.test i)
    (t.val⁻¹ • t.val • z) =
    componentTest (N := 2) (R.color i) (placeTest Δ t 0 (R.test i)) (t.val • z)
  rw [inv_smul_smul₀ t.property.ne']
  change t.val ^ (Δ-3) • (R.test i z • EuclideanSpace.single (R.color i) (1:ℝ)) =
    placeTest Δ t 0 (R.test i) (t.val • z) • EuclideanSpace.single (R.color i) (1:ℝ)
  rw [placeTest_zero,smul_smul]

private theorem homogeneous (a : Atom) (Q : FieldLaw 2) (Δ c : ℝ) (ω : Field 2) :
    (Dual.remote Δ (Read.block Q a.val)).apply (c • ω) =
    c ^ a.val.n * (Dual.remote Δ (Read.block Q a.val)).apply ω := by
  let R := Dual.remote Δ (Read.block Q a.val)
  let g (i : Fin a.val.n) := componentTest (N := 2) (R.color i) (R.test i)
  change (∏ i, Read.gain Q * (c * ω (g i))) =
    c ^ a.val.n * (∏ i, Read.gain Q * ω (g i))
  simp only [mul_left_comm (Read.gain Q) c, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem sample (hS : IsRawField S) {a b : Spacing}
    (he : Dilation.mesh (reciprocalScale t) a = b)
    (ha : 0 < probeNorm ν S f a) (hb : 0 < probeNorm ν S f b)
    (Δ : ℝ) (σ : SpinConfiguration 2) :
    Bond.Single.field Δ t ((probeUnit ν S f a).val • S a σ) =
      (t.val^Δ * (probeNorm ν S f b / probeNorm ν S f a)) •
        ((probeUnit ν S f b).val • S b σ) := by
  subst b
  apply ContinuousLinearMap.ext
  intro g
  change t.val^(Δ-3) * ((probeUnit ν S f a).val * S a σ (Dilation.pull (reciprocalScale t) g)) =
    _ * ((probeUnit ν S f _).val * S _ σ g)
  have ht := t.property
  rw [Dilation.raw hS,Real.rpow_sub ht,show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  simp only [probeUnit,dite_eq_left ha,dite_eq_left hb]
  rw [show (reciprocalScale t).val = t.val⁻¹ from rfl]
  field_simp

theorem enlarge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (ht : (n:ℝ) = t.val) {x : Read.space Q Δ}
    (hobs : Observed ν hS f Q Δ h.pos p t Y x) :
    ∃ h' : Realizes ν S f (fun i => n*u i) Q, Observed ν hS f Q Δ h'.pos p unit Y x := by
  have hn : 0 < n := Nat.cast_pos.mp (ht.symm ▸ t.property : 0 < (n:ℝ))
  have hm : StrictMono (fun i => n*u i) :=
    fun _ _ hi => Nat.mul_lt_mul_of_pos_left (h.strict hi) hn
  have hp := fun i => Nat.mul_pos hn (h.pos i)
  let a i := reciprocal (u i) (h.pos i)
  let b i := reciprocal (n*u i) (hp i)
  have he (i : ℕ) : Dilation.mesh (reciprocalScale t) (a i) = b i := by
    apply Subtype.ext
    simp only [a,b,reciprocal,reciprocalScale,Dilation.mesh,Nat.cast_mul,ht,mul_inv]
  have ha := vanishing_reciprocal h.strict h.pos
  have hb := vanishing_reciprocal hm hp
  obtain ⟨hl,hc⟩ := Equator.Orbit.fixed_mesh hν hS hf ha h.limit.1 (reciprocalScale t)
  rw [Equator.Orbit.act_eq_of_scales hν hS hf h.cluster sc] at hl
  rw [Equator.Orbit.gain_eq_rpow hν hS hf h.cluster sc] at hc
  have h' : Realizes ν S f (fun i => n*u i) Q :=
    ⟨hm,hp,Selection.probe_limit_of_tendsto hν hS hf hb
      (hl.congr fun i => congrArg (law ν S (probeUnit ν S f)) (he i))⟩
  let c i := t.val^Δ * (probeNorm ν S f (b i) / probeNorm ν S f (a i))
  have hc' : Tendsto c atTop (𝓝 1) := by
    have hd := hc.const_mul (t.val^Δ)
    rw [show (reciprocalScale t).val = t.val⁻¹ from rfl, Real.inv_rpow t.property.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos t.property _).ne'] at hd
    exact hd.congr fun i => by dsimp only [c]; rw [← he]
  refine ⟨h',fun w => ?_⟩
  let A := Read.atom w
  have hd := ((hc'.pow A.val.n).mono_left hk)
  rw [one_pow] at hd
  have hv := (hobs w).div hd one_ne_zero
  rw [div_one] at hv
  refine hv.congr' ?_
  have hu := probe_pos hν hS hf
  filter_upwards [((NonGaussian.Ratio.tendsto_atBot_of_vanishing ha).eventually hu).filter_mono hk,
    ((NonGaussian.Ratio.tendsto_atBot_of_vanishing hb).eventually hu).filter_mono hk,
    hd.eventually_ne one_ne_zero] with i hi hj hne
  have hr (σ : SpinConfiguration 2) :
      Read.observation ν hS f Q Δ t A (h.pos i) σ =
      c i ^ A.val.n * Read.observation ν hS f Q Δ unit A (h'.pos i) σ := by
    let R := Dual.remote Δ (Read.block Q A.val)
    change (R.shrink Δ t).apply ((probeUnit ν S f (a i)).val • S (a i) σ) =
      c i ^ A.val.n * (R.shrink Δ unit).apply ((probeUnit ν S f (b i)).val • S (b i) σ)
    rw [Row.shrink_unit,shrink,sample hS (he i) hi hj]
    exact homogeneous A Q Δ (c i) _
  rw [Pi.div_apply,div_eq_iff hne,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change Y i σ * Read.observation ν hS f Q Δ t A (h.pos i) σ = _
  rw [hr,mul_left_comm]
  exact mul_comm _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
end
