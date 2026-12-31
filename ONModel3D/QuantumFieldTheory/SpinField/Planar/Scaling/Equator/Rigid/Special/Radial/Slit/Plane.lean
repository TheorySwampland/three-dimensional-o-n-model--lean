module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Raw
import Mathlib.Tactic.Linarith

/-! Join a signed box to an actual slit. The terminal layer of
the box may be merely Borel and the slit starts at the cut. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian StatisticalMechanics
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Stress.Fixed.Construction.Displacement (coord_le)
open Selection.Network.Mobius (Table)
open Selection.Threshold (Fiber)
open Thermal.Exclusion
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Positive.Cross.Plane (State embed)
open Thermal.Exclusion.Detection.Positive.Disk (project0)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (atTime reverse_lower project_reverse reverse_twice)
open Thermal.Exclusion.Delete.Exterior (split_plane shifted_integral center time_order)
open Thermal.Exclusion.Wall (vacuum)
open Mixing (borel)
open Positive.Opposite (reverse)
open Stiffness.Markov (upper lower reindex reindex_symm)
open scoped Topology InnerProductSpace

theorem join_plane {X : Observable} {Y : Wall.Observable} {p : ℕ} (hb : IsBoundedObservable X)
    (hx : DependsOn X (lower 2 (p:ℤ))) (hy : DependsOn Y (upper 2 0)) :
    (∫ σ, X σ * atTime p Y σ ∂vacuum) = ⟪borel p X,embed (project0 Y)⟫_ℝ := by
  have he : embed (project0 Y) = Cross.wave 0 (reverse Y) := by
    rw [← Mixing.Purify.read_eq,Mixing.Purify.read,Disk.Slit.recenter_time,Nat.cast_zero,neg_zero,
      Disk.Slit.time_zero,project_reverse]
  have h := split_plane (p := p) (a := 0) (Y := reverse Y) hb hx (by
    rw [Nat.cast_zero]
    exact reverse_lower hy)
  rw [he,← h,reverse_twice,← shifted_integral p (fun σ => X (reindex (Transfer.move p).symm σ) *
    Y (shift (center 0) σ))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hz (τ : SpinConfiguration 2) : shift (center 0) τ = τ := by
    funext x
    change τ (center 0 + x) = τ x
    simp [center]
  have hp : reindex (Transfer.move p).symm (shift (center p) σ) = σ := reindex_symm _ _
  dsimp only
  rw [hz,hp]
  rfl

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H) {q : ℕ → ℕ} {R s : ℝ} {Z : Table} {x : P.E}
    {Y : ℕ → Wall.Observable}

theorem join_limit (hs : R ≤ s) (hq : Tendsto (fun i => (q i : ℝ)/E.N i) u (𝓝 s))
    (hy : ∀ i, DependsOn (Y i) (upper 2 0))
    (hw : Disk.Cone.Realizes E.C (fun i => project0 (Y i)) x) (h : E.ready R Z) :
    Tendsto (fun i => ∫ σ, E.family Z i σ * atTime (q i) (Y i) σ ∂E.ν.toMeasure)
      u (𝓝 (E.test R Z (E.p (s-R) (E.j x)))) := by
  obtain ⟨r,b,M,hb,hr,hM,hX,hR⟩ := h
  obtain ⟨v,hv,hv'⟩ := E.planes.reads hb hr hM hX hR
  have hf := hv' s hs
  rw [E.test_apply (by linarith) hv,E.heats.symmetric _ (sub_nonneg.mpr hs)]
  have h₁ := inner_plane hf hq x
  have h₂ : Tendsto (fun i => ⟪E.C.lift i x,borel (q i) (E.family Z i)⟫_ℝ)
      u (𝓝 (⟪E.p (s-R) v,E.j x⟫_ℂ).re) :=
    h₁.congr fun _ => real_inner_comm ..
  have h₃ := Cross.inner_move h₂ hw (hf.norm (fun z => E.j.norm_map z) hq)
  refine h₃.congr' ?_
  filter_upwards [hX,(time_order E.planes.top hr hq (by linarith)).1] with i hi hi'
  have hd : DependsOn (E.family Z i) (lower 2 (q i:ℤ)) :=
    hi.2.1.mono fun _ he => ((coord_le he 2).2).trans (Int.ofNat_le.mpr hi'.le)
  have he : E.ν.toMeasure = vacuum := by rw [free_unique E.free Threshold.free_at_chi]
  rw [he,join_plane hi.1 hd (hy i),real_inner_comm]

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
